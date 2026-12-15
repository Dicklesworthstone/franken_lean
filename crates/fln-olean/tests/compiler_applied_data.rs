//! Applied data fields keep the pinned compiler interface across a native module.
#![forbid(unsafe_code)]

use fln_core::expr::{BinderInfo, Expr, ExprNode};
use fln_core::level::Level;
use fln_core::name::Name;
use fln_env::constants::{ConstantInfo, ConstantVal, ConstructorVal, InductiveVal};
use fln_olean::decl::DeclDecoder;
use fln_olean::format;
use fln_olean::ir::IrType;
use fln_olean::region::{ModuleImport, OleanView, WalkBudget};
use fln_olean::write::source::{CompilerData, SourceMetadata, encode_module_with_source_metadata};
use fln_olean::write::{ModuleWriteInput, OleanWriteHeader, WriteBudget};
use fln_rt::convert::Conversion;
use fln_rt::native_heap::NativeHeap;
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::process::Command;

fn n(value: &str) -> Name {
    Name::from_components(value.split('.'))
}

fn c(value: &str) -> Expr {
    Expr::const_(n(value), vec![])
}

fn var(index: u32) -> Expr {
    Expr::bvar(index).unwrap()
}

fn app(name: &str, arguments: impl IntoIterator<Item = Expr>) -> Expr {
    arguments.into_iter().fold(c(name), Expr::app)
}

fn arrow(domain: Expr, body: Expr) -> Expr {
    Expr::forall_e(n("argument"), domain, body, BinderInfo::Default)
}

fn family(
    label: &str,
    parameters: u32,
    recursive: bool,
    constructors: Vec<Vec<Expr>>,
) -> Vec<ConstantInfo> {
    let name = n(label);
    let constructors: Vec<_> = constructors
        .into_iter()
        .enumerate()
        .map(|(index, fields)| {
            let count = fields.len() as u32;
            let result = (0..parameters).fold(c(label), |result, parameter| {
                Expr::app(result, var(count + parameters - parameter - 1))
            });
            let fields =
                fields
                    .into_iter()
                    .enumerate()
                    .rev()
                    .fold(result, |body, (index, domain)| {
                        Expr::forall_e(
                            Name::num(n("field"), index as u64),
                            domain,
                            body,
                            BinderInfo::Default,
                        )
                    });
            let type_ = (0..parameters).rev().fold(fields, |body, parameter| {
                Expr::forall_e(
                    Name::num(n("parameter"), u64::from(parameter)),
                    Expr::sort(Level::one()),
                    body,
                    BinderInfo::Implicit,
                )
            });
            ConstantInfo::Ctor(ConstructorVal {
                base: ConstantVal {
                    name: Name::str(name.clone(), format!("ctor{index}")),
                    level_params: vec![],
                    type_,
                },
                induct: name.clone(),
                cidx: index as u32,
                num_params: parameters,
                num_fields: count,
                is_unsafe: false,
            })
        })
        .collect();
    let type_ = (0..parameters)
        .rev()
        .fold(Expr::sort(Level::one()), |body, parameter| {
            Expr::forall_e(
                Name::num(n("parameter"), u64::from(parameter)),
                Expr::sort(Level::one()),
                body,
                BinderInfo::Implicit,
            )
        });
    let inductive = InductiveVal {
        base: ConstantVal {
            name: name.clone(),
            level_params: vec![],
            type_,
        },
        num_params: parameters,
        num_indices: 0,
        all: vec![name],
        ctors: constructors
            .iter()
            .map(|ctor| ctor.name().clone())
            .collect(),
        num_nested: 0,
        is_rec: recursive,
        is_unsafe: false,
        is_reflexive: false,
    };
    let mut declarations = vec![ConstantInfo::Induct(inductive)];
    declarations.extend(constructors);
    declarations
}

fn fixtures() -> Vec<ConstantInfo> {
    let mut constants = family("AppliedOption", 1, false, vec![vec![], vec![var(0)]]);
    constants.extend(family(
        "AppliedList",
        1,
        true,
        vec![vec![], vec![var(0), app("AppliedList", [var(1)])]],
    ));
    constants.extend(family("AppliedPair", 2, false, vec![vec![var(1), var(1)]]));
    constants.extend(family(
        "AppliedSum",
        2,
        false,
        vec![vec![var(1)], vec![var(0)]],
    ));
    constants.extend(family("AppliedWrapper", 1, false, vec![vec![var(0)]]));
    constants
}

fn inductive<'a>(constants: &'a [ConstantInfo], label: &str) -> &'a InductiveVal {
    let Some(ConstantInfo::Induct(inductive)) =
        constants.iter().find(|info| info.name() == &n(label))
    else {
        panic!("missing fixture family {label}");
    };
    inductive
}

fn project(constants: &[ConstantInfo], label: &str) -> Option<CompilerData> {
    CompilerData::from_inductive_metadata(
        inductive(constants, label),
        |name| constants.iter().find(|info| info.name() == name),
        |_| Ok::<_, ()>(()),
    )
    .unwrap()
}

fn encode(
    constants: &[ConstantInfo],
    imports: &[ModuleImport],
    data: &[CompilerData],
    auxiliary: &[Name],
) -> Vec<u8> {
    encode_module_with_source_metadata(
        ModuleWriteInput {
            is_module: false,
            imports,
            constants,
            extra_const_names: &[],
        },
        &SourceMetadata {
            compiler_data: data.to_vec(),
            aux_recursors: auxiliary.to_vec(),
            ..SourceMetadata::default()
        },
        OleanWriteHeader {
            version: 2,
            flags: 1,
            lean_version: format::PIN_TAG.strip_prefix('v').unwrap(),
            githash: format::PIN_COMMIT,
            base_addr: 2 * format::REGION_ALIGN as u64,
        },
        WriteBudget::default(),
    )
    .unwrap()
    .bytes
}

fn mono_types(bytes: &[u8], keep: &BTreeSet<Name>) -> BTreeMap<Name, Expr> {
    let view = OleanView::parse(bytes).unwrap();
    let blocks = view
        .extension_payloads(WalkBudget::default(), 16 << 20)
        .unwrap();
    let block = blocks
        .iter()
        .find(|block| block.name == n("Lean.Compiler.LCNF.monoTypeExt"))
        .expect("persisted mono-type map");
    let mut conversion = Conversion::new();
    let mut heap = NativeHeap::new();
    let mut result = BTreeMap::new();
    let mut previous: Option<Name> = None;
    for bytes in &block.entries {
        let entry = fln_rt::region::materialize(bytes, 0).unwrap();
        assert_eq!(entry.obj_tag(), 0);
        assert_eq!(
            entry.header().other,
            2,
            "MapDeclarationExtension stores pairs"
        );
        let name = conversion.project_name(&entry.ctor_child(0)).unwrap();
        if let Some(previous) = &previous {
            assert!(previous.quick_cmp(&name).is_lt());
        }
        previous = Some(name.clone());
        if keep.contains(&name) {
            let handle = conversion
                .project_expr(&mut heap, &entry.ctor_child(1))
                .unwrap();
            assert!(
                result
                    .insert(name, heap.get(handle).unwrap().clone())
                    .is_none()
            );
        }
    }
    result
}

fn telescope(mut ty: &Expr) -> (Vec<Expr>, Expr) {
    let mut domains = Vec::new();
    while let ExprNode::ForallE {
        binder_type, body, ..
    } = ty.node()
    {
        domains.push(binder_type.clone());
        ty = body;
    }
    (domains, ty.clone())
}

#[test]
fn applied_fields_and_callbacks_preserve_nested_mono_arguments() {
    let mut constants = fixtures();
    let callback = arrow(
        app("AppliedList", [c("Nat")]),
        app("AppliedOption", [c("String")]),
    );
    let fields = vec![
        c("Bool"),
        app("AppliedList", [app("AppliedOption", [c("Nat")])]),
        app("AppliedPair", [c("UInt32"), c("Float")]),
        app("AppliedSum", [c("Nat"), c("String")]),
        callback.clone(),
    ];
    constants.extend(family("AppliedRecord", 0, false, vec![fields.clone()]));
    constants.extend(family(
        "AppliedSingle",
        0,
        false,
        vec![vec![app("AppliedOption", [c("Bool")])]],
    ));
    constants.extend(family(
        "AppliedGeneric",
        1,
        false,
        vec![vec![
            app("AppliedList", [var(0)]),
            arrow(
                app("AppliedOption", [var(1)]),
                app("AppliedPair", [var(2), c("Nat")]),
            ),
        ]],
    ));
    constants.extend(family("AppliedCallback", 0, false, vec![vec![callback]]));
    let labels = [
        "AppliedRecord",
        "AppliedSingle",
        "AppliedGeneric",
        "AppliedCallback",
    ];
    let data: Vec<_> = labels
        .iter()
        .map(|label| {
            let ind = inductive(&constants, label);
            assert!(
                CompilerData::from_inductive(
                    ind,
                    |name| constants.iter().find(|info| info.name() == name),
                    |_| Ok::<_, ()>(()),
                )
                .unwrap()
                .is_none(),
                "metadata must not authorize a new FIR layout",
            );
            project(&constants, label).unwrap()
        })
        .collect();
    assert_eq!(data[0].carrier(), &IrType::Object);
    assert_eq!(
        data[0].constructors().next().unwrap().1,
        [
            IrType::UInt8,
            IrType::TObject,
            IrType::Object,
            IrType::Object,
            IrType::Object,
        ],
    );
    assert_eq!(data[1].unboxed_field(), Some(&IrType::TObject));
    assert_eq!(data[3].unboxed_field(), Some(&IrType::Object));
    let keep = data
        .iter()
        .flat_map(|row| row.constructors().map(|(name, _)| name.clone()))
        .collect();
    let rows = mono_types(&encode(&constants, &[], &data, &[]), &keep);
    assert_eq!(
        telescope(&rows[&n("AppliedRecord.ctor0")]),
        (fields, c("AppliedRecord")),
    );
    let single = app("AppliedOption", [c("Bool")]);
    assert_eq!(
        telescope(&rows[&n("AppliedSingle.ctor0")]),
        (vec![single.clone()], single),
    );
    let any = c("lcAny");
    assert_eq!(
        telescope(&rows[&n("AppliedGeneric.ctor0")]),
        (
            vec![
                c("lcErased"),
                app("AppliedList", [any.clone()]),
                arrow(
                    app("AppliedOption", [any.clone()]),
                    app("AppliedPair", [any.clone(), c("Nat")]),
                ),
            ],
            app("AppliedGeneric", [any]),
        ),
    );
}

#[test]
fn applied_metadata_refuses_specialization_dependencies_and_recursive_callbacks() {
    let mut constants = fixtures();
    let refused = [
        app("AppliedWrapper", [c("Bool")]),
        app("AppliedOption", [c("Nat"), c("Bool")]),
        app("AppliedPair", [c("Nat")]),
        Expr::app(
            Expr::const_(n("AppliedOption"), vec![Level::one()]),
            c("Nat"),
        ),
        app("Array", [c("Nat")]),
    ];
    for (index, field) in refused.into_iter().enumerate() {
        let label = format!("AppliedRefusal{index}");
        constants.extend(family(&label, 0, false, vec![vec![field]]));
        assert!(project(&constants, &label).is_none(), "{label}");
    }
    constants.extend(family(
        "AppliedDependent",
        0,
        false,
        // An earlier value binder must not masquerade as a type parameter.
        vec![vec![c("Nat"), app("AppliedOption", [var(0)])]],
    ));
    assert!(project(&constants, "AppliedDependent").is_none());
    constants.extend(family(
        "AppliedRecursiveCallback",
        1,
        true,
        vec![vec![arrow(
            c("Nat"),
            app("AppliedRecursiveCallback", [var(1)]),
        )]],
    ));
    assert!(project(&constants, "AppliedRecursiveCallback").is_none());
    constants.extend(family(
        "AppliedNestedRecursive",
        1,
        true,
        vec![vec![app(
            "AppliedList",
            [app("AppliedNestedRecursive", [var(0)])],
        )]],
    ));
    assert!(project(&constants, "AppliedNestedRecursive").is_none());
}

#[test]
fn applied_traversal_charges_arguments_and_bounds_expression_depth() {
    let mut constants = fixtures();
    let nested = (0..8).fold(c("Nat"), |ty, _| app("AppliedOption", [ty]));
    constants.extend(family("AppliedBudget", 0, false, vec![vec![nested]]));
    assert!(project(&constants, "AppliedBudget").is_some());
    let mut remaining = 40usize;
    let result = CompilerData::from_inductive_metadata(
        inductive(&constants, "AppliedBudget"),
        |name| constants.iter().find(|info| info.name() == name),
        |work| {
            remaining = remaining.checked_sub(work).ok_or("budget")?;
            Ok(())
        },
    );
    assert!(matches!(result, Err("budget")));
    let nested = (0..65).fold(c("Nat"), |ty, _| app("AppliedOption", [ty]));
    constants.extend(family("AppliedTooDeep", 0, false, vec![vec![nested]]));
    assert!(project(&constants, "AppliedTooDeep").is_none());
}

#[test]
fn applied_metadata_matches_the_pin_and_compiles_a_fresh_downstream_consumer() {
    let Some(lean) = std::env::var_os("FLN_REFERENCE_LEAN")
        .or_else(|| std::env::var_os("FLN_REFERENCE_BIN"))
        .map(PathBuf::from)
    else {
        assert_ne!(
            std::env::var("FLN_REQUIRE_REFERENCE").as_deref(),
            Ok("1"),
            "the exact pinned Lean executable is required",
        );
        eprintln!("skipping applied-data oracle: FLN_REFERENCE_LEAN is unset");
        return;
    };
    let hash = Command::new(&lean).arg("--githash").output().unwrap();
    assert!(hash.status.success());
    assert_eq!(
        String::from_utf8(hash.stdout).unwrap().trim(),
        format::PIN_COMMIT,
    );
    let nonce = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let directory = std::env::temp_dir().join(format!(
        "fln-applied-compiler-data-{}-{nonce}",
        std::process::id(),
    ));
    std::fs::create_dir_all(&directory).unwrap();
    let source = r#"import Init.Core
universe u v
inductive AppliedList (α : Type u) where
  | nil
  | cons (head : α) (tail : AppliedList α)
inductive AppliedOption (α : Type u) where
  | none
  | some (value : α)
structure AppliedPair (α : Type u) (β : Type v) where
  first : α
  second : β
inductive AppliedSum (α : Type u) (β : Type v) where
  | inl (value : α)
  | inr (value : β)
structure AppliedPacket where
  enabled : Bool
  values : AppliedList (AppliedOption Nat)
  pair : AppliedPair Nat String
  choice : AppliedSum Nat String
  run : AppliedList Nat → AppliedOption String
structure AppliedGeneric (α : Type u) where
  values : AppliedList α
  run : AppliedOption α → AppliedPair α Nat
structure AppliedPoly where
  run : {α : Type} → AppliedList α → AppliedList α
structure AppliedWrapper (α : Type) where
  value : α
structure AppliedSpecializedWrapper where
  value : AppliedWrapper Bool
inductive AppliedValueFamily (n : Nat) where
  | mk (value : Nat)
structure AppliedValueParameter where
  value : AppliedValueFamily 3
inductive AppliedRecursiveCallback (α : Type) where
  | node (run : Nat → AppliedRecursiveCallback α)
inductive AppliedNestedRecursive where
  | node (children : AppliedList AppliedNestedRecursive)
"#;
    std::fs::write(directory.join("AppliedData.lean"), source).unwrap();
    let output = Command::new(&lean)
        .current_dir(&directory)
        .args(["-j", "1", "-o", "AppliedData.olean", "AppliedData.lean"])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "pin fixture: {}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    let bytes = std::fs::read(directory.join("AppliedData.olean")).unwrap();
    fln_olean::pin::check_pinned_header(&bytes).unwrap();
    let view = OleanView::parse(&bytes).unwrap();
    let constants = DeclDecoder::new(&view, WalkBudget::default())
        .decode_module_constants()
        .unwrap();
    let labels = [
        "AppliedList",
        "AppliedOption",
        "AppliedPair",
        "AppliedSum",
        "AppliedPacket",
        "AppliedGeneric",
        "AppliedPoly",
    ];
    let data: Vec<_> = labels
        .iter()
        .map(|label| {
            project(&constants, label)
                .unwrap_or_else(|| panic!("missing applied compiler metadata for {label}"))
        })
        .collect();
    for label in [
        "AppliedSpecializedWrapper",
        "AppliedValueParameter",
        "AppliedRecursiveCallback",
        "AppliedNestedRecursive",
    ] {
        assert!(project(&constants, label).is_none(), "{label}");
    }
    let keep: BTreeSet<_> = data
        .iter()
        .flat_map(|row| {
            std::iter::once(row.name().clone())
                .chain(row.constructors().map(|(name, _)| name.clone()))
        })
        .collect();
    let actual = view
        .extension_payloads(WalkBudget::default(), 16 << 20)
        .unwrap();
    let auxiliary_block = actual
        .iter()
        .find(|block| block.name == n(fln_olean::source_extensions::AUX_RECURSOR_EXTENSION))
        .expect("the pin records primitive auxiliary recursors");
    let auxiliary = fln_olean::source_extensions::decode(
        std::slice::from_ref(auxiliary_block),
        fln_olean::source_extensions::DecodeLimits::default(),
    )
    .unwrap()
    .aux_recursors;
    let imports = view.module_data(WalkBudget::default()).unwrap().imports;
    let native = encode(&constants, &imports, &data, &auxiliary);
    let expected = mono_types(&bytes, &keep);
    assert_eq!(expected.len(), keep.len());
    assert_eq!(mono_types(&native, &keep), expected);
    let consumer = r#"import AppliedData
@[noinline] def head (xs : AppliedList Nat) : Nat :=
  match xs with | .nil => 0 | .cons n _ => n
@[noinline] def first (xs : AppliedList (AppliedOption Nat)) : Nat :=
  match xs with
  | .nil => 0
  | .cons .none _ => 0
  | .cons (.some n) _ => n
@[noinline] def usePacket (packet : AppliedPacket) : Nat :=
  match packet with
  | .mk enabled values pair choice run =>
    let p := match pair with | .mk n s => n + s.length
    let c := match choice with | .inl n => n | .inr s => s.length
    let r := match run (.cons 5 .nil) with | .none => 0 | .some s => s.length
    if enabled then first values + p + c + r else 0
@[noinline] def useGeneric (value : AppliedGeneric Nat) : Nat :=
  match value with
  | .mk values run =>
    match run (.some (head values)) with | .mk n m => n + m
@[noinline] def usePoly (value : AppliedPoly) : Nat :=
  match value with | .mk run => head (run (.cons 37 .nil))
#eval usePacket (.mk true (.cons (.some 7) .nil) (.mk 11 "abc") (.inr "hello")
  (fun _ => .some "done"))
#eval useGeneric (.mk (.cons 9 .nil)
  (fun value => match value with | .none => .mk 0 1 | .some n => .mk n 4))
#eval usePoly (.mk (fun {_} xs => xs))
"#;
    std::fs::write(directory.join("AppliedConsumer.lean"), consumer).unwrap();
    assert!(
        !directory.join("AppliedData.ir").exists(),
        "the consumer must compile from fresh metadata without producer IR",
    );
    let run = || {
        Command::new(&lean)
            .current_dir(&directory)
            .env("LEAN_PATH", &directory)
            .args(["-j", "1", "AppliedConsumer.lean"])
            .output()
            .unwrap()
    };
    let reference = run();
    assert!(
        reference.status.success(),
        "reference consumer: {}\n{}",
        String::from_utf8_lossy(&reference.stdout),
        String::from_utf8_lossy(&reference.stderr),
    );
    assert_eq!(
        String::from_utf8_lossy(&reference.stdout).trim(),
        "30\n13\n37"
    );
    std::fs::write(directory.join("AppliedData.olean"), native).unwrap();
    let actual = run();
    assert!(
        actual.status.success(),
        "native module consumer: {}\n{}",
        String::from_utf8_lossy(&actual.stdout),
        String::from_utf8_lossy(&actual.stderr),
    );
    assert_eq!(actual.stdout, reference.stdout);
    let missing: Vec<_> = data
        .into_iter()
        .filter(|row| row.name() != &n("AppliedPacket"))
        .collect();
    std::fs::write(
        directory.join("AppliedData.olean"),
        encode(&constants, &imports, &missing, &auxiliary),
    )
    .unwrap();
    let refused = run();
    assert!(!refused.status.success());
    assert!(
        String::from_utf8_lossy(&refused.stdout).contains("was not compiled"),
        "missing cache control: {}\n{}",
        String::from_utf8_lossy(&refused.stdout),
        String::from_utf8_lossy(&refused.stderr),
    );
}
