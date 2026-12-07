//! Source floating-point signatures, boxed callbacks and reduced entry points.

#![forbid(unsafe_code)]

use super::*;
use fln::imported_ir::{CompiledIr, EntryArgument, VerifiedPartition};
use fln_olean::ir::IrModule;

const ALIASES: &str = "abbrev IRFloat := Float\nabbrev IRFloat32 := Float32\n";

struct Case {
    label: &'static str,
    ty: String,
    body: String,
    application: String,
    expected: u64,
    params: Vec<IrType>,
    result: IrType,
    arguments: Option<Vec<EntryArgument>>,
    reduced: Option<(String, String)>,
    higher_universe: bool,
}

fn cases(wide: bool) -> Vec<Case> {
    let (family, other, scalar, opposite, negative_zero, one, one_half, two, three_half, nan) =
        if wide {
            (
                "Float",
                "Float32",
                IrType::Float,
                IrType::Float32,
                0x8000_0000_0000_0000,
                0x3ff0_0000_0000_0000,
                0x3ff8_0000_0000_0000,
                0x4000_0000_0000_0000,
                0x400c_0000_0000_0000,
                0x7ff8_0000_0000_0000,
            )
        } else {
            (
                "Float32",
                "Float",
                IrType::Float32,
                IrType::Float,
                0x8000_0000,
                0x3f80_0000,
                0x3fc0_0000,
                0x4000_0000,
                0x4060_0000,
                0x7fc0_0000,
            )
        };
    let argument = |bits| {
        if wide {
            EntryArgument::FloatBits(bits)
        } else {
            EntryArgument::Float32Bits(bits as u32)
        }
    };
    let bits = |x: f64| {
        if wide {
            x.to_bits()
        } else {
            u64::from((x as f32).to_bits())
        }
    };
    let observe = |expression| format!("({expression}).toBits.toNat");
    let mut result = vec![
        Case {
            label: "constant",
            ty: family.into(),
            body: "-0.0".into(),
            application: observe("compiled".into()),
            expected: negative_zero,
            params: vec![],
            result: scalar.clone(),
            arguments: Some(vec![]),
            reduced: None,
            higher_universe: false,
        },
        Case {
            label: "identity",
            ty: format!("{family} -> {family}"),
            body: "fun x => x".into(),
            application: observe(format!("compiled ({family}.ofBits {negative_zero})")),
            expected: negative_zero,
            params: vec![scalar.clone()],
            result: scalar.clone(),
            arguments: Some(vec![argument(negative_zero)]),
            reduced: None,
            higher_universe: false,
        },
        Case {
            label: "affine",
            ty: format!("{family} -> {family} -> {family}"),
            body: "fun x y => x * y + 0.5".into(),
            application: observe("compiled 1.5 2.0".into()),
            expected: three_half,
            params: vec![scalar.clone(), scalar.clone()],
            result: scalar.clone(),
            arguments: Some(vec![argument(one_half), argument(two)]),
            reduced: None,
            higher_universe: false,
        },
        Case {
            label: "scalar-math",
            ty: format!("{family} -> {family} -> {family}"),
            body: format!("fun x y => {family}.sqrt ({family}.pow x y)"),
            application: observe("compiled 4.0 3.0".into()),
            expected: bits(8.0),
            params: vec![scalar.clone(), scalar.clone()],
            result: scalar.clone(),
            arguments: Some(vec![argument(bits(4.0)), argument(bits(3.0))]),
            reduced: None,
            higher_universe: false,
        },
        Case {
            label: "repeated-nan",
            ty: format!("{family} -> {family} -> {family}"),
            body: "fun x _ => x - x".into(),
            application: observe(format!("compiled ({family}.ofBits {nan}) 1.0")),
            expected: nan,
            params: vec![scalar.clone(), scalar.clone()],
            result: scalar.clone(),
            arguments: Some(vec![argument(nan), argument(one)]),
            reduced: Some((
                format!("{family} -> {family}"),
                observe(format!("compiled ({family}.ofBits {nan})")),
            )),
            higher_universe: false,
        },
        Case {
            label: "unused-width",
            ty: format!("{other} -> {family} -> {family}"),
            body: "fun _ x => x".into(),
            application: observe("compiled 1.0 (-0.0)".into()),
            expected: negative_zero,
            params: vec![opposite.clone(), scalar.clone()],
            result: scalar.clone(),
            arguments: Some(vec![
                if wide {
                    EntryArgument::Float32Bits(0x3f80_0000)
                } else {
                    EntryArgument::FloatBits(0x3ff0_0000_0000_0000)
                },
                argument(negative_zero),
            ]),
            reduced: Some((
                format!("{family} -> {family}"),
                observe("compiled (-0.0)".into()),
            )),
            higher_universe: false,
        },
        Case {
            label: "erased-type",
            ty: format!("Type -> {family} -> {family}"),
            body: "fun _ x => x".into(),
            application: observe("compiled Nat (-0.0)".into()),
            expected: negative_zero,
            params: vec![IrType::Erased, scalar.clone()],
            result: scalar.clone(),
            arguments: Some(vec![EntryArgument::Erased, argument(negative_zero)]),
            reduced: Some((
                format!("{family} -> {family}"),
                observe("compiled (-0.0)".into()),
            )),
            higher_universe: true,
        },
        Case {
            label: "erased-proof",
            ty: format!("forall (x : {family}), x = x -> {family}"),
            body: "fun x _ => x".into(),
            application: observe("compiled (-0.0) rfl".into()),
            expected: negative_zero,
            params: vec![scalar.clone(), IrType::Erased],
            result: scalar.clone(),
            arguments: Some(vec![argument(negative_zero), EntryArgument::Erased]),
            reduced: Some((
                format!("{family} -> {family}"),
                observe("compiled (-0.0)".into()),
            )),
            higher_universe: false,
        },
        Case {
            label: "callback",
            ty: format!("({family} -> {family}) -> {family} -> {family}"),
            body: "fun f x => f x".into(),
            application: observe("compiled (fun x => x + 1.0) 2.5".into()),
            expected: three_half,
            params: vec![IrType::Object, scalar.clone()],
            result: scalar.clone(),
            arguments: None,
            reduced: None,
            higher_universe: false,
        },
        Case {
            label: "conversion",
            ty: format!("{family} -> {other}"),
            body: format!("fun x => {family}.to{other} x"),
            application: observe("compiled 1.5".into()),
            expected: if wide {
                0x3fc0_0000
            } else {
                0x3ff8_0000_0000_0000
            },
            params: vec![scalar.clone()],
            result: opposite,
            arguments: Some(vec![argument(one_half)]),
            reduced: None,
            higher_universe: false,
        },
    ];
    result.push(Case {
        label: "alias",
        ty: format!("IR{family} -> IR{family} -> IR{family}"),
        body: "fun x y => x * y + 0.5".into(),
        application: observe("compiled 1.5 2.0".into()),
        expected: three_half,
        params: vec![scalar.clone(), scalar.clone()],
        result: scalar,
        arguments: Some(vec![argument(one_half), argument(two)]),
        reduced: None,
        higher_universe: false,
    });
    result
}

fn with_aliases(base: &Engine) -> Engine {
    base.check_source_files(
        &[ALIASES.as_bytes()],
        &KVMap::new(),
        fln::SourceCheckLimits::new(EngineAdmissionLimits::new(limits().kernel)),
    )
    .unwrap()
    .into_complete()
    .unwrap()
    .engine
}

fn compile_case(base: &Engine, case: &Case) -> ir::DefinitionCompilation {
    let source = format!("def compiled : {} := {}\n", case.ty, case.body);
    let (declaration, checked) = checked_definition(base, &source);
    let mut no_execution = limits();
    no_execution.vm.max_steps = 0;
    let compiled = ir::compile_source_definition(
        base,
        declaration,
        &KVMap::new(),
        no_execution,
        CompileLimits::default(),
    )
    .unwrap_or_else(|error| panic!("{source}: {error:?}"))
    .into_complete()
    .unwrap();
    assert_definition_admission(base, &checked, &compiled, &KVMap::new());
    compiled
}

fn declaration<'a>(module: &'a IrModule, label: &str) -> &'a IrDecl {
    module
        .decls
        .iter()
        .find(|row| row.name() == &name(label))
        .unwrap()
}

#[test]
fn source_float_abi_retains_scalar_slots_and_releases_owned_boxes() {
    let base = with_aliases(&base());
    let root = base.logical_root(&KVMap::new());
    for wide in [false, true] {
        for case in cases(wide) {
            let compiled = compile_case(&base, &case);
            let IrDecl::Function {
                params,
                result,
                body,
                ..
            } = declaration(&compiled.module, "compiled")
            else {
                panic!("source function");
            };
            assert_eq!(
                params.iter().map(|p| p.ty.clone()).collect::<Vec<_>>(),
                case.params
            );
            assert_eq!(result, &case.result);
            let unboxed = body
                .stmts
                .iter()
                .find_map(|statement| match statement {
                    IrStmt::VDecl {
                        ty,
                        expr: IrExpr::Unbox { x },
                        ..
                    } if ty == result => Some(*x),
                    _ => None,
                })
                .expect("source result unboxes its owned float");
            assert!(body.stmts.iter().any(|statement| {
                matches!(statement, IrStmt::Dec { x, n: 1, checked: true, .. } if *x == unboxed)
            }));
            if params.is_empty() {
                assert!(
                    !compiled
                        .module
                        .decls
                        .iter()
                        .any(|row| row.name() == &name("compiled._boxed"))
                );
            } else {
                let IrDecl::Function {
                    params: boxed,
                    result,
                    body,
                    ..
                } = declaration(&compiled.module, "compiled._boxed")
                else {
                    panic!("boxed source function");
                };
                assert_eq!(result, &IrType::Object);
                for (source, boxed) in params.iter().zip(boxed) {
                    assert!(!boxed.borrow);
                    if matches!(source.ty, IrType::Float | IrType::Float32) {
                        assert_eq!(boxed.ty, IrType::Object, "Float32 is a heap object too");
                        assert!(body.stmts.iter().any(|statement| {
                            matches!(statement, IrStmt::Dec { x, n: 1, checked: true, .. } if *x == boxed.x)
                        }));
                    }
                }
            }
            if case.reduced.is_some() {
                let IrDecl::Function {
                    params,
                    result,
                    body,
                    ..
                } = declaration(&compiled.module, "compiled._redArg")
                else {
                    panic!("reduced floating function");
                };
                assert_eq!(params.len(), 1);
                assert_eq!(params[0].ty, case.result);
                assert_eq!(result, &case.result);
                if case.label == "unused-width" || case.label == "repeated-nan" {
                    assert!(body.stmts.iter().any(|statement| matches!(
                        statement,
                        IrStmt::VDecl {
                            ty: IrType::Float | IrType::Float32,
                            expr: IrExpr::Lit(IrLit::Num(IrNat::Small(0))),
                            ..
                        }
                    )));
                }
            }
        }
    }
    assert_eq!(base.logical_root(&KVMap::new()), root);
}

#[test]
fn source_float_abi_refuses_unproved_models_and_resource_exhaustion() {
    let bare = Engine::from_environment(fln::Environment::new())
        .admit_declarations(
            &[
                fln_elab::seed::nat_seed_declaration(),
                fln_elab::seed::bool_seed_declaration(),
            ],
            &KVMap::new(),
            EngineAdmissionLimits::new(limits().kernel),
        )
        .unwrap()
        .into_complete()
        .unwrap()
        .engine;
    for family in ["Float", "Float32"] {
        let fake = bare
            .check_source_files(
                &[format!("structure {family} where\n  value : Nat\n").as_bytes()],
                &KVMap::new(),
                fln::SourceCheckLimits::new(EngineAdmissionLimits::new(limits().kernel)),
            )
            .unwrap()
            .into_complete()
            .unwrap()
            .engine;
        let root = fake.logical_root(&KVMap::new());
        let (declaration, _) = checked_definition(
            &fake,
            &format!("def compiled (x : {family}) : {family} := x\n"),
        );
        assert!(matches!(
            ir::compile_source_definition(
                &fake,
                declaration,
                &KVMap::new(),
                limits(),
                CompileLimits::default(),
            ),
            Err(ir::DefinitionCompileError::Ir(
                ir::CompileError::Unsupported {
                    what: "source floating-point model"
                }
            ))
        ));
        assert_eq!(fake.logical_root(&KVMap::new()), root);
    }
    let base = base();
    let (declaration, _) = checked_definition(&base, "def compiled (x : Float32) : Float32 := x\n");
    let root = base.logical_root(&KVMap::new());
    assert!(matches!(
        ir::compile_source_definition(
            &base,
            declaration,
            &KVMap::new(),
            limits(),
            CompileLimits {
                max_work: 0,
                ..CompileLimits::default()
            },
        ),
        Err(ir::DefinitionCompileError::Ir(ir::CompileError::Limit))
    ));
    assert_eq!(base.logical_root(&KVMap::new()), root);
}

fn reference_required() -> Option<PathBuf> {
    let Some(lean) = reference() else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "pinned Reference required"
        );
        eprintln!("SKIP: source Float IR consumer requires the pin");
        return None;
    };
    let identity = Command::new(&lean).arg("--githash").output().unwrap();
    assert!(identity.status.success());
    assert_eq!(
        String::from_utf8(identity.stdout).unwrap().trim(),
        fln::OLEAN_PIN_COMMIT
    );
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
    let path = root.join(format!(
        "source-float-ir-{}-{unique}-{label}",
        std::process::id()
    ));
    std::fs::create_dir_all(&path).unwrap();
    path
}

fn native_replay(
    module: &IrModule,
    entry: &str,
    arguments: &[EntryArgument],
) -> (CompiledIr, VmExit) {
    static PARTITION: std::sync::OnceLock<VerifiedPartition> = std::sync::OnceLock::new();
    let partition = PARTITION.get_or_init(|| {
        let path = std::env::var_os("FLN_BUILTIN_PARTITION")
            .or_else(|| std::env::var_os("FLN_REFERENCE_PARTITION"))
            .map(PathBuf::from)
            .unwrap_or_else(|| {
                fln_core::checked_workspace_root!().join("contracts/builtin_partition.tsv")
            });
        let text = std::fs::read_to_string(&path).unwrap_or_else(|error| {
            panic!(
                "{}: {error}; run scripts/extract/census_materialize.sh",
                path.display()
            )
        });
        VerifiedPartition::from_pinned_tsv(&text).unwrap()
    });
    let users = module.decls.iter().map(|row| row.name().clone()).collect();
    let compiled = fln::imported_ir::compile(
        std::slice::from_ref(module),
        &name(entry),
        arguments,
        partition,
        &users,
        Default::default(),
    )
    .unwrap_or_else(|error| panic!("{entry}: {error:?}"));
    let exit = compiled
        .execute(limits().vm, None)
        .outcome
        .into_complete()
        .unwrap();
    (compiled, exit)
}

fn native_result(
    module: &IrModule,
    entry: &str,
    arguments: &[EntryArgument],
) -> fln::ClosedFloatValue {
    let (compiled, exit) = native_replay(module, entry, arguments);
    compiled.closed_float_value(&exit).unwrap().unwrap()
}

fn pin_case(lean: &Path, case: &Case, compiled: &IrModule) {
    let dir = directory(case.label);
    std::fs::write(
        dir.join("NativeIrCase.lean"),
        format!(
            "module\npublic section\n{ALIASES}opaque compiled : {} := {}\n",
            case.ty, case.body
        ),
    )
    .unwrap();
    assert_probe(
        Command::new(lean)
            .current_dir(&dir)
            .args(["-j1", "-o", "NativeIrCase.olean", "NativeIrCase.lean"])
            .output()
            .unwrap(),
        &dir,
        "compile",
        "",
    );
    let original = std::fs::read(dir.join("NativeIrCase.ir")).unwrap();
    let imports = "import Lean.Environment\nimport Lean.ImportingFlag\nimport NativeIrCase";
    let probe = RuntimeProbe {
        ty: &case.ty,
        application: &case.application,
        entry: "compiled",
        check_meta: false,
        higher_universe: case.higher_universe,
        heap_call: None,
    };
    let expected = format!("{}\n{}", case.expected, case.expected);
    for (label, bytes) in [
        ("original", original.clone()),
        ("native", encode(compiled, &original)),
    ] {
        std::fs::write(dir.join("NativeIrCase.ir"), bytes).unwrap();
        assert_probe(
            consume_ir_with_imports(lean, &dir, label, &probe, imports),
            &dir,
            label,
            &expected,
        );
        if let Some((ty, application)) = &case.reduced {
            let reduced = RuntimeProbe {
                ty,
                application,
                entry: "compiled._redArg",
                higher_universe: false,
                ..probe
            };
            let label = format!("{label}-reduced");
            assert_probe(
                consume_ir_with_imports(lean, &dir, &label, &reduced, imports),
                &dir,
                &label,
                &expected,
            );
        }
    }
    if matches!(case.label, "constant" | "affine" | "numeric-literal") {
        let mut mutant = compiled.clone();
        let IrDecl::Function {
            params,
            result,
            body,
            ..
        } = mutant
            .decls
            .iter_mut()
            .find(|row| row.name() == &name("compiled"))
            .unwrap()
        else {
            panic!("source float entry");
        };
        let x = params.len() as u64 + 1;
        *body = IrBody {
            stmts: vec![IrStmt::VDecl {
                x,
                ty: result.clone(),
                expr: IrExpr::Lit(IrLit::Num(IrNat::Small(99))),
            }],
            terminal: Box::new(IrTerminal::Ret(IrArg::Var(x))),
        };
        let bits = if *result == IrType::Float {
            99.0f64.to_bits()
        } else {
            u64::from(99.0f32.to_bits())
        };
        std::fs::write(dir.join("NativeIrCase.ir"), encode(&mutant, &original)).unwrap();
        assert_probe(
            consume_ir_with_imports(lean, &dir, "mutant", &probe, imports),
            &dir,
            "mutant",
            &format!("{bits}\n{bits}"),
        );
    }
}

#[test]
fn the_pin_and_native_importer_agree_on_scalar_math_and_classification() {
    let Some(lean) = reference_required() else {
        return;
    };
    let base = base();
    for wide in [false, true] {
        let math = cases(wide)
            .into_iter()
            .find(|case| case.label == "scalar-math")
            .unwrap();
        let compiled = compile_case(&base, &math);
        let expected = if wide {
            fln::ClosedFloatValue::Float(math.expected)
        } else {
            fln::ClosedFloatValue::Float32(math.expected as u32)
        };
        assert_eq!(
            native_result(
                &compiled.module,
                "compiled",
                math.arguments.as_ref().unwrap()
            ),
            expected
        );
        pin_case(&lean, &math, &compiled.module);

        // Signed zero, the smallest positive subnormal, negative infinity and
        // a quiet NaN with a payload distinguish all three predicates.
        let (family, scalar, patterns) = if wide {
            (
                "Float",
                IrType::Float,
                [
                    0x8000_0000_0000_0000,
                    1,
                    0xfff0_0000_0000_0000,
                    0x7ff8_0000_0000_1234,
                ],
            )
        } else {
            (
                "Float32",
                IrType::Float32,
                [0x8000_0000, 1, 0xff80_0000, 0x7fc0_1234],
            )
        };
        for (predicate, mask) in [("isFinite", 0b0011), ("isInf", 0b0100), ("isNaN", 0b1000)] {
            let application = patterns
                .iter()
                .enumerate()
                .map(|(i, bits)| {
                    format!(
                        "(if compiled ({family}.ofBits {bits}) then {} else 0)",
                        1 << i
                    )
                })
                .collect::<Vec<_>>()
                .join(" + ");
            let case = Case {
                label: predicate,
                ty: format!("{family} -> Bool"),
                body: format!("fun x => {family}.{predicate} x"),
                application,
                expected: mask,
                params: vec![scalar.clone()],
                result: IrType::UInt8,
                arguments: None,
                reduced: None,
                higher_universe: false,
            };
            let compiled = compile_case(&base, &case);
            for (i, bits) in patterns.into_iter().enumerate() {
                let arg = if wide {
                    EntryArgument::FloatBits(bits)
                } else {
                    EntryArgument::Float32Bits(bits as u32)
                };
                let (_, exit) = native_replay(&compiled.module, "compiled", &[arg]);
                assert_eq!(
                    fln::closed_vm_value(&exit).unwrap(),
                    Some(fln::ClosedVmValue::Scalar(((mask >> i) & 1) as usize)),
                    "{family}.{predicate} on {bits:#x}"
                );
            }
            pin_case(&lean, &case, &compiled.module);
        }
    }
}

#[test]
fn the_pin_executes_source_float_signatures_reduced_entries_and_callbacks() {
    let Some(lean) = reference_required() else {
        return;
    };
    let base = with_aliases(&base());
    for wide in [false, true] {
        for case in cases(wide) {
            let compiled = compile_case(&base, &case);
            if let Some(arguments) = &case.arguments {
                let expected = if case.result == IrType::Float {
                    fln::ClosedFloatValue::Float(case.expected)
                } else {
                    fln::ClosedFloatValue::Float32(case.expected as u32)
                };
                assert_eq!(
                    native_result(&compiled.module, "compiled", arguments),
                    expected
                );
                if case.reduced.is_some() {
                    let kept = if case.label == "repeated-nan" || case.label == "erased-proof" {
                        0
                    } else {
                        1
                    };
                    assert_eq!(
                        native_result(
                            &compiled.module,
                            "compiled._redArg",
                            &arguments[kept..kept + 1]
                        ),
                        expected,
                    );
                }
            }
            if case.label == "identity" {
                let patterns = if wide {
                    [0, 1, 0x7ff0_0000_0000_0000, 0xfff8_0000_0000_1234]
                } else {
                    [0, 1, 0x7f80_0000, 0xffc0_1234]
                };
                for bits in patterns {
                    let (argument, expected) = if wide {
                        (
                            EntryArgument::FloatBits(bits),
                            fln::ClosedFloatValue::Float(bits),
                        )
                    } else {
                        (
                            EntryArgument::Float32Bits(bits as u32),
                            fln::ClosedFloatValue::Float32(bits as u32),
                        )
                    };
                    assert_eq!(
                        native_result(&compiled.module, "compiled", &[argument]),
                        expected,
                        "source boxing must preserve the raw scalar payload",
                    );
                }
            }
            pin_case(&lean, &case, &compiled.module);
        }
    }
}

#[test]
fn the_pin_and_native_importer_agree_on_numeric_float_literal_rounding() {
    let Some(lean) = reference_required() else {
        return;
    };
    for (family, ty, decimal, literal, expected) in [
        (
            "Float",
            IrType::Float,
            "18446744073709553665",
            IrNat::Big(vec![2049, 1]),
            0x43f0_0000_0000_0000,
        ),
        (
            "Float32",
            IrType::Float32,
            "9223372586610589697",
            IrNat::Small((1_u64 << 63) + (1_u64 << 39) + 1),
            0x5f00_0001,
        ),
    ] {
        // The original pin runs its actual ofNat. The replacement goes through
        // the IR interpreter's numeric-literal path, and the native replay uses
        // our bounded importer. These cases detect the pin's mantissa truncation
        // and a spurious intermediate binary64 conversion for Float32.
        let case = Case {
            label: "numeric-literal",
            ty: family.into(),
            body: format!("{family}.ofNat {decimal}"),
            application: "compiled.toBits.toNat".into(),
            expected,
            params: vec![],
            result: ty.clone(),
            arguments: Some(vec![]),
            reduced: None,
            higher_universe: false,
        };
        let module = IrModule {
            decls: vec![IrDecl::Function {
                name: name("compiled"),
                params: vec![],
                result: ty.clone(),
                body: IrBody {
                    stmts: vec![IrStmt::VDecl {
                        x: 1,
                        ty: ty.clone(),
                        expr: IrExpr::Lit(IrLit::Num(literal)),
                    }],
                    terminal: Box::new(IrTerminal::Ret(IrArg::Var(1))),
                },
                sorry_dep: None,
            }],
            ..IrModule::default()
        };
        let native = native_result(&module, "compiled", &[]);
        assert_eq!(
            native,
            if ty == IrType::Float {
                fln::ClosedFloatValue::Float(expected)
            } else {
                fln::ClosedFloatValue::Float32(expected as u32)
            }
        );
        pin_case(&lean, &case, &module);
    }
}

#[test]
fn the_pin_executes_public_float_abi_over_the_complete_imported_model() {
    let Some(lean) = reference_required() else {
        return;
    };
    let library = std::env::var_os("FLN_REFERENCE_LIB")
        .map(PathBuf::from)
        .unwrap_or_else(|| lean.parent().unwrap().parent().unwrap().join("lib/lean"));
    let stack = 256 * 1024 * 1024;
    std::thread::Builder::new()
        .stack_size(stack)
        .spawn(move || {
            let base = with_aliases(&imported_strings(&library, stack, "Init.Data.OfScientific"));
            let root = base.logical_root(&KVMap::new());
            for wide in [false, true] {
                for case in cases(wide)
                    .into_iter()
                    .filter(|case| matches!(case.label, "affine" | "unused-width"))
                {
                    let compiled = compile_case(&base, &case);
                    pin_case(&lean, &case, &compiled.module);
                }
            }
            assert_eq!(base.logical_root(&KVMap::new()), root);
        })
        .unwrap()
        .join()
        .unwrap();
}
