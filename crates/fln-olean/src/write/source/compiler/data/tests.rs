use super::*;
use crate::decl::DeclDecoder;
use crate::region::{OleanView, OpaqueExtensionBlock, WalkBudget};
use fln_rt::convert::Conversion;
use fln_rt::native_heap::NativeHeap;
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::process::Command;

fn name(value: &str) -> Name {
    Name::from_components(value.split('.'))
}

fn encode(metadata: &SourceMetadata, budget: WriteBudget) -> WResult<EncodedModule> {
    encode_module_with_source_metadata(
        ModuleWriteInput {
            is_module: false,
            imports: &[],
            constants: &[],
            extra_const_names: &[],
        },
        metadata,
        OleanWriteHeader {
            version: 2,
            flags: 1,
            lean_version: format::PIN_TAG.strip_prefix('v').unwrap(),
            githash: format::PIN_COMMIT,
            base_addr: 2 * format::REGION_ALIGN as u64,
        },
        budget,
    )
}

const SOURCE: &str = r#"import Init.Core
inductive WriterEnum where | a | b | c
inductive WriterSingleton where | only
inductive WriterMixed where | empty | text (n : Nat) (s : String)
structure WriterRecord where
  text : String
  size : Nat
inductive WriterHeap where | text (s : String) | number (n : Nat)
inductive WriterBinders where | empty | data {n : Nat} {{s : String}}
inductive WriterWrapper where | mk (n : Nat)
structure WriterStringWrapper where
  value : String
inductive WriterBorrowed where | mk (n : @& Nat) (s : String)
inductive WriterScalar where | mk (b : Bool) (n : Nat)
structure WriterInterleaved where
  first : Bool
  number : Nat
  second : Bool
  text : String
structure WriterAllBools where
  first : Bool
  second : Bool
  third : Bool
inductive WriterScalarSum where | empty | value (b : Bool)
inductive WriterScalarHeap where | bit (b : Bool) | text (s : String)
inductive WriterBoolWrapper where | mk (b : Bool)
inductive WriterWideScalar where | mk (b : UInt32) (n : Nat)
inductive WriterProof where | mk (p : True) (n : Nat)
inductive WriterParam (α : Type) where | mk (value : α)
inductive WriterIndexed : Nat → Type where | zero : WriterIndexed 0
inductive WriterRecursive where | stop | next (tail : WriterRecursive)
inductive WriterRecursiveHeap where
  | leaf (n : Nat) (s : String)
  | node (left : WriterRecursiveHeap) (flag : Bool) (right : WriterRecursiveHeap)
inductive WriterRecursiveFirst where
  | next (tail : WriterRecursiveFirst) (flag : Bool) (n : Nat)
  | stop
inductive WriterRecursiveOnly where | next (tail : WriterRecursiveOnly)
inductive WriterHigherRecursive where | node (children : Nat → WriterHigherRecursive)
inductive WriterProp : Prop where | intro
"#;

fn fixture() -> Option<(PathBuf, PathBuf, Vec<u8>)> {
    fixture_for(SOURCE)
}

fn fixture_for(source: &str) -> Option<(PathBuf, PathBuf, Vec<u8>)> {
    let Some(lean) = std::env::var_os("FLN_REFERENCE_LEAN")
        .or_else(|| std::env::var_os("FLN_REFERENCE_BIN"))
        .map(PathBuf::from)
    else {
        assert_ne!(
            std::env::var("FLN_REQUIRE_REFERENCE").as_deref(),
            Ok("1"),
            "this test requires the exact pinned Lean executable"
        );
        eprintln!("skipping actual compiler-data oracle: FLN_REFERENCE_LEAN is unset");
        return None;
    };
    let hash = Command::new(&lean).arg("--githash").output().unwrap();
    assert!(hash.status.success());
    assert_eq!(
        String::from_utf8(hash.stdout).unwrap().trim(),
        format::PIN_COMMIT,
        "compiler-data layouts require the exact pin"
    );
    let nonce = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let directory =
        std::env::temp_dir().join(format!("fln-compiler-data-{}-{nonce}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    std::fs::write(directory.join("WriterData.lean"), source).unwrap();
    let output = Command::new(&lean)
        .current_dir(&directory)
        .args(["-j", "1", "-o", "WriterData.olean", "WriterData.lean"])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "actual pin fixture failed: {}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let bytes = std::fs::read(directory.join("WriterData.olean")).unwrap();
    crate::pin::check_pinned_header(&bytes).unwrap();
    Some((lean, directory, bytes))
}

fn projection(constants: &[ConstantInfo]) -> Vec<CompilerData> {
    constants
        .iter()
        .filter_map(|constant| {
            let ConstantInfo::Induct(inductive) = constant else {
                return None;
            };
            CompilerData::from_inductive(
                inductive,
                |name| constants.iter().find(|constant| constant.name() == name),
                |_| Ok::<_, ()>(()),
            )
            .unwrap()
        })
        .collect()
}

fn closed_family(
    family: &str,
    recursive: bool,
    fields: Vec<Vec<Expr>>,
) -> (InductiveVal, Vec<ConstantInfo>) {
    use fln_env::constants::{ConstantVal, ConstructorVal};

    let family = name(family);
    let constructors: Vec<_> = fields
        .into_iter()
        .enumerate()
        .map(|(index, fields)| {
            let num_fields = fields.len() as u32;
            let ty = fields.into_iter().enumerate().rev().fold(
                Expr::const_(family.clone(), Vec::new()),
                |body, (field, ty)| {
                    Expr::forall_e(
                        Name::num(Name::anonymous(), field as u64),
                        ty,
                        body,
                        BinderInfo::Default,
                    )
                },
            );
            ConstantInfo::Ctor(ConstructorVal {
                base: ConstantVal {
                    name: Name::str(family.clone(), format!("ctor{index}")),
                    level_params: Vec::new(),
                    type_: ty,
                },
                induct: family.clone(),
                cidx: index as u32,
                num_params: 0,
                num_fields,
                is_unsafe: false,
            })
        })
        .collect();
    let inductive = InductiveVal {
        base: ConstantVal {
            name: family.clone(),
            level_params: Vec::new(),
            type_: Expr::sort(Level::one()),
        },
        num_params: 0,
        num_indices: 0,
        all: vec![family],
        ctors: constructors
            .iter()
            .map(|ctor| ctor.name().clone())
            .collect(),
        num_nested: 0,
        is_rec: recursive,
        is_unsafe: false,
        is_reflexive: false,
    };
    (inductive, constructors)
}

fn project_closed(inductive: &InductiveVal, constructors: &[ConstantInfo]) -> Option<CompilerData> {
    CompilerData::from_inductive(
        inductive,
        |name| {
            constructors
                .iter()
                .find(|constructor| constructor.name() == name)
        },
        |_| Ok::<_, ()>(()),
    )
    .unwrap()
}

#[test]
fn recursive_data_uses_the_complete_family_carrier_in_every_self_field() {
    let constant = |value| Expr::const_(name(value), Vec::new());
    for (family, fields, carrier, expected) in [
        (
            "WriterList",
            vec![
                vec![],
                vec![
                    constant("Nat"),
                    constant("WriterList"),
                    constant("Bool"),
                    constant("String"),
                ],
            ],
            IrType::TObject,
            vec![
                vec![],
                vec![
                    IrType::TObject,
                    IrType::TObject,
                    IrType::UInt8,
                    IrType::Object,
                ],
            ],
        ),
        (
            "WriterTree",
            vec![
                vec![constant("Nat"), constant("Bool")],
                vec![
                    constant("WriterTree"),
                    constant("Bool"),
                    constant("WriterTree"),
                ],
            ],
            IrType::Object,
            vec![
                vec![IrType::TObject, IrType::UInt8],
                vec![IrType::Object, IrType::UInt8, IrType::Object],
            ],
        ),
        (
            "WriterLateStop",
            vec![vec![constant("WriterLateStop"), constant("Bool")], vec![]],
            IrType::TObject,
            vec![vec![IrType::TObject, IrType::UInt8], vec![]],
        ),
        (
            "WriterOnlySelf",
            vec![vec![constant("WriterOnlySelf")]],
            IrType::Object,
            vec![vec![IrType::Object]],
        ),
    ] {
        let (inductive, constructors) = closed_family(family, true, fields);
        let projected = project_closed(&inductive, &constructors).unwrap();
        assert!(projected.is_recursive(), "{family}");
        assert!(projected.unboxed_field().is_none(), "{family}");
        assert_eq!(projected.carrier(), &carrier, "{family}");
        assert_eq!(
            projected
                .constructors()
                .map(|(_, fields)| fields.to_vec())
                .collect::<Vec<_>>(),
            expected,
            "{family}",
        );
        // Even the one-constructor, one-self-field family is recursive and
        // cannot acquire the primitive wrapper's reduced constructor result.
        for constructor in &projected.constructors {
            let mut result = &constructor.mono_type;
            while let ExprNode::ForallE { body, .. } = result.node() {
                result = body;
            }
            assert_eq!(result, &constant(family), "{family}");
        }
        // This also walks and encodes the recursive mono types: the projection
        // must not need a recursive object graph or an already compiled cache.
        encode(
            &SourceMetadata {
                compiler_data: vec![projected],
                ..SourceMetadata::default()
            },
            WriteBudget::default(),
        )
        .unwrap();
        assert_eq!(
            CompilerData::from_inductive(
                &inductive,
                |name| constructors.iter().find(|ctor| ctor.name() == name),
                |_| Err("work limit"),
            )
            .unwrap_err(),
            "work limit",
        );
    }
}

#[test]
fn recursive_projection_rejects_special_and_nonuniform_representations() {
    let constant = |value| Expr::const_(name(value), Vec::new());
    for family in ["Nat", "Int", "Lean.Name"] {
        let (inductive, constructors) = closed_family(
            family,
            true,
            vec![
                vec![],
                vec![constant(family), constant("Nat"), constant("String")],
            ],
        );
        assert!(
            project_closed(&inductive, &constructors).is_none(),
            "{family}"
        );
    }
    for (recursive, fields) in [
        (false, vec![vec![], vec![constant("WriterInvalid")]]),
        (true, vec![vec![], vec![constant("Nat")]]),
        (
            true,
            vec![vec![Expr::forall_e(
                name("n"),
                constant("Nat"),
                constant("WriterInvalid"),
                BinderInfo::Default,
            )]],
        ),
        (true, vec![vec![constant("UnrelatedFamily")]]),
    ] {
        let (inductive, constructors) = closed_family("WriterInvalid", recursive, fields);
        assert!(project_closed(&inductive, &constructors).is_none());
    }
    // Recursion does not bypass any of the established closed-family bounds.
    let (inductive, constructors) = closed_family(
        "WriterBounded",
        true,
        vec![vec![], vec![constant("WriterBounded")]],
    );
    for unsupported in [
        InductiveVal {
            num_indices: 1,
            ..inductive.clone()
        },
        InductiveVal {
            num_params: 1,
            ..inductive.clone()
        },
        InductiveVal {
            num_nested: 1,
            ..inductive.clone()
        },
        InductiveVal {
            all: vec![name("WriterBounded"), name("Other")],
            ..inductive.clone()
        },
    ] {
        assert!(project_closed(&unsupported, &constructors).is_none());
    }
}

#[test]
fn compiler_data_rejects_allocator_overflow_even_without_constructor_code() {
    use fln_env::constants::{ConstantVal, ConstructorVal};

    // Identity functions and callbacks need only the signature's data layout;
    // there need not be a constructor instruction for FIR's field bound to see.
    // The shared projection must therefore enforce the physical bound itself.
    for (count, accepted) in [(255, true), (256, false), (257, false)] {
        let family = name("WriterBoundary");
        let constructor = name("WriterBoundary.mk");
        let inductive = InductiveVal {
            base: ConstantVal {
                name: family.clone(),
                level_params: Vec::new(),
                type_: Expr::sort(Level::one()),
            },
            num_params: 0,
            num_indices: 0,
            all: vec![family.clone()],
            ctors: vec![constructor.clone()],
            num_nested: 0,
            is_rec: false,
            is_unsafe: false,
            is_reflexive: false,
        };
        let ty = (0..count)
            .rev()
            .fold(Expr::const_(family.clone(), Vec::new()), |body, index| {
                Expr::forall_e(
                    Name::num(Name::anonymous(), index as u64),
                    Expr::const_(name("Nat"), Vec::new()),
                    body,
                    BinderInfo::Default,
                )
            });
        let constructor = ConstantInfo::Ctor(ConstructorVal {
            base: ConstantVal {
                name: constructor,
                level_params: Vec::new(),
                type_: ty,
            },
            induct: family,
            cidx: 0,
            num_params: 0,
            num_fields: count,
            is_unsafe: false,
        });
        let projected = CompilerData::from_inductive(
            &inductive,
            |name| (name == constructor.name()).then_some(&constructor),
            |_| Ok::<_, ()>(()),
        )
        .unwrap();
        assert_eq!(projected.is_some(), accepted, "{count} object fields");
        if let Some(projected) = projected {
            assert_eq!(projected.carrier(), &IrType::Object);
            assert_eq!(projected.constructors().len(), 1);
            assert_eq!(projected.constructors().next().unwrap().1.len(), 255);
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
enum FieldValue {
    Erased,
    Object {
        index: usize,
        ty: Expr,
    },
    Scalar {
        size: usize,
        offset: usize,
        ty: Expr,
    },
}

#[derive(Debug, PartialEq, Eq)]
enum MapValue {
    Nontrivial,
    Trivial {
        constructor: Name,
        parameters: usize,
        field: usize,
    },
    Type(Expr),
    Constructor {
        name: Name,
        index: usize,
        size: usize,
        scalar_bytes: usize,
        fields: Vec<FieldValue>,
    },
}

fn expression(conversion: &mut Conversion, heap: &mut NativeHeap, value: &Obj) -> Expr {
    let handle = conversion.project_expr(heap, value).unwrap();
    heap.get(handle).unwrap().clone()
}

fn maps(blocks: &[OpaqueExtensionBlock], keep: &BTreeSet<Name>) -> Vec<BTreeMap<Name, MapValue>> {
    let mut conversion = Conversion::new();
    let mut heap = NativeHeap::new();
    extension_names()
        .into_iter()
        .enumerate()
        .map(|(index, key)| {
            let block = blocks
                .iter()
                .find(|block| block.name == key)
                .unwrap_or_else(|| {
                    panic!("missing actual compiler cache {}", key.to_display_string())
                });
            let mut rows = BTreeMap::new();
            let mut previous: Option<Name> = None;
            for bytes in &block.entries {
                let entry = fln_rt::region::materialize(bytes, 0).unwrap();
                assert_eq!(entry.obj_tag(), 0);
                assert_eq!(entry.header().other, 2, "map entries are Name × value");
                let name = conversion.project_name(&entry.ctor_child(0)).unwrap();
                if let Some(previous) = &previous {
                    assert!(previous.quick_cmp(&name).is_lt(), "pin binary-search order");
                }
                previous = Some(name.clone());
                if !keep.contains(&name) {
                    continue;
                }
                let value = entry.ctor_child(1);
                let value = match index {
                    0 | 1 => {
                        if value.is_scalar() {
                            assert_eq!(value.unbox(), layout::OPTION_NONE);
                            MapValue::Nontrivial
                        } else {
                            assert_eq!(value.obj_tag(), usize::from(layout::OPTION_SOME));
                            assert_eq!(value.header().other as usize, layout::OPTION_SOME_POINTERS);
                            let info = value.ctor_child(layout::OPTION_SOME_VAL);
                            assert_eq!(info.obj_tag(), 0);
                            assert_eq!(
                                info.header().other as usize,
                                ir::LCNF_TRIVIAL_STRUCTURE_INFO_POINTERS
                            );
                            MapValue::Trivial {
                                constructor: conversion
                                    .project_name(
                                        &info.ctor_child(ir::LCNF_TRIVIAL_STRUCTURE_INFO_CTOR_NAME),
                                    )
                                    .unwrap(),
                                parameters: info
                                    .ctor_child(ir::LCNF_TRIVIAL_STRUCTURE_INFO_NUM_PARAMS)
                                    .unbox(),
                                field: info
                                    .ctor_child(ir::LCNF_TRIVIAL_STRUCTURE_INFO_FIELD_IDX)
                                    .unbox(),
                            }
                        }
                    }
                    2 | 3 => MapValue::Type(expression(&mut conversion, &mut heap, &value)),
                    4 => {
                        assert_eq!(value.obj_tag(), 0);
                        assert_eq!(value.header().other, 2);
                        let info = value.ctor_child(0);
                        assert_eq!(info.obj_tag(), 0);
                        assert_eq!(info.header().other, 5);
                        let ctor_name = conversion.project_name(&info.ctor_child(0)).unwrap();
                        assert_eq!(info.ctor_child(3).unbox(), 0, "no usize fields");
                        let array = value.ctor_child(1);
                        let fields = (0..array.array_view().0)
                            .map(|index| {
                                let field = array.array_child(index);
                                if field.is_scalar() {
                                    assert_eq!(
                                        field.unbox(),
                                        usize::from(ir::LCNF_CTOR_FIELD_ERASED)
                                    );
                                    return FieldValue::Erased;
                                }
                                match field.obj_tag() {
                                    tag if tag == usize::from(ir::LCNF_CTOR_FIELD_OBJECT) => {
                                        assert_eq!(
                                            field.header().other as usize,
                                            ir::LCNF_CTOR_FIELD_OBJECT_POINTERS
                                        );
                                        FieldValue::Object {
                                            index: field
                                                .ctor_child(ir::LCNF_CTOR_FIELD_OBJECT_I)
                                                .unbox(),
                                            ty: expression(
                                                &mut conversion,
                                                &mut heap,
                                                &field.ctor_child(ir::LCNF_CTOR_FIELD_OBJECT_TYPE),
                                            ),
                                        }
                                    }
                                    tag if tag == usize::from(ir::LCNF_CTOR_FIELD_SCALAR) => {
                                        assert_eq!(
                                            field.header().other as usize,
                                            ir::LCNF_CTOR_FIELD_SCALAR_POINTERS
                                        );
                                        FieldValue::Scalar {
                                            size: field
                                                .ctor_child(ir::LCNF_CTOR_FIELD_SCALAR_SZ)
                                                .unbox(),
                                            offset: field
                                                .ctor_child(ir::LCNF_CTOR_FIELD_SCALAR_OFFSET)
                                                .unbox(),
                                            ty: expression(
                                                &mut conversion,
                                                &mut heap,
                                                &field.ctor_child(ir::LCNF_CTOR_FIELD_SCALAR_TYPE),
                                            ),
                                        }
                                    }
                                    tag => panic!("unexpected compiler data field {tag}"),
                                }
                            })
                            .collect();
                        MapValue::Constructor {
                            name: ctor_name,
                            index: info.ctor_child(1).unbox(),
                            size: info.ctor_child(2).unbox(),
                            scalar_bytes: info.ctor_child(4).unbox(),
                            fields,
                        }
                    }
                    _ => unreachable!(),
                };
                assert!(rows.insert(name, value).is_none());
            }
            rows
        })
        .collect()
}

fn native_module(
    constants: &[ConstantInfo],
    imports: &[crate::region::ModuleImport],
    data: &[CompilerData],
    aux_recursors: &[Name],
) -> Vec<u8> {
    let header = OleanWriteHeader {
        version: 2,
        flags: 1,
        lean_version: format::PIN_TAG.strip_prefix('v').unwrap(),
        githash: format::PIN_COMMIT,
        base_addr: 2 * format::REGION_ALIGN as u64,
    };
    let mut encoder = Encoder::new(WriteBudget::default(), header.version).unwrap();
    // The five compiler data maps are rebuilt below. Retain the independent
    // auxiliary-recursor tags of these logical declarations: the pin recognizes
    // an imported `.casesOn` by its tag as well as its name. Without the tag it
    // incorrectly reaches ordinary-call lowering in this stripped fixture and
    // asks for an executable signature that primitive cases do not need.
    let blocks = encoder
        .source_blocks(&SourceMetadata {
            compiler_data: data.to_vec(),
            aux_recursors: aux_recursors.to_vec(),
            ..SourceMetadata::default()
        })
        .unwrap();
    let entries = encoder.array(blocks).unwrap();
    let root = encoder
        .module_root_with_entries(
            ModuleWriteInput {
                is_module: false,
                imports,
                constants,
                extra_const_names: &[],
            },
            Some(entries),
        )
        .unwrap();
    finish_region(
        encoder,
        root,
        build_header(header).unwrap(),
        header.version,
        header.base_addr,
    )
    .unwrap()
    .bytes
}

fn assert_live_readers(
    lean: &std::path::Path,
    directory: &std::path::Path,
    constants: &[ConstantInfo],
    imports: &[crate::region::ModuleImport],
    data: &[CompilerData],
    aux_recursors: &[Name],
) {
    // These are the actual strict pin readers, not a second Rust decoder.
    // No cached state is shared between invocations. The fixture's logical
    // declarations came from the pin; the complete compiler caches below are
    // replaced with newly constructed native bytes before each invocation.
    let reader = r#"import Lean
import WriterData
open Lean Elab Command Compiler LCNF
run_cmd liftCoreM do
  for n in [``WriterEnum, ``WriterSingleton, ``WriterMixed, ``WriterRecord, ``WriterHeap, ``WriterBinders,
      ``WriterScalar, ``WriterInterleaved, ``WriterAllBools, ``WriterScalarSum, ``WriterScalarHeap,
      ``WriterRecursive, ``WriterRecursiveHeap, ``WriterRecursiveFirst, ``WriterRecursiveOnly,
      ``WriterWrapper, ``WriterStringWrapper, ``WriterBoolWrapper] do
    let wrapper := n == ``WriterWrapper || n == ``WriterStringWrapper || n == ``WriterBoolWrapper
    for info? in [(← hasTrivialStructure? n), (← hasTrivialImpureStructure? n)] do
      match info? with
      | none => if wrapper then throwError "missing trivial wrapper cache"
      | some info =>
        unless wrapper && info.ctorName == Name.str n "mk" && info.numParams == 0 && info.fieldIdx == 0 do
          throwError "wrong trivial wrapper cache"
    unless (← getOtherDeclMonoType n) == mkConst `lcErased do throwError "wrong mono type"
    let ty ← nameToImpureType n
    let expected := if n == ``WriterEnum then `UInt8
      else if n == ``WriterSingleton then `tagged
      else if n == ``WriterMixed || n == ``WriterBinders || n == ``WriterScalarSum ||
          n == ``WriterRecursive || n == ``WriterRecursiveFirst then `tobj else `obj
    unless ty == mkConst expected do throwError "wrong impure carrier"
    let publicExpected := if n == ``WriterWrapper then `tobj
      else if n == ``WriterStringWrapper then `obj
      else if n == ``WriterBoolWrapper then `UInt8 else expected
    unless (← toImpureType (mkConst n)) == mkConst publicExpected do
      throwError "wrong public wrapper carrier"
    let .inductInfo iv ← getConstInfo n | throwError "missing type"
    for c in iv.ctors do
      let mono ← getOtherDeclMonoType c
      if wrapper then
        let fieldType := mkConst <| if n == ``WriterWrapper then `Nat
          else if n == ``WriterStringWrapper then `String else `Bool
        let .forallE _ domain result _ := mono | throwError "wrong wrapper constructor mono type"
        unless domain == fieldType && result == fieldType do throwError "unreduced wrapper mono result"
      let layout ← getCtorLayout c
      unless layout.ctorInfo.name == c do throwError "wrong constructor owner"
      let mut objects := 0
      let mut scalarBytes := 0
      for field in layout.fieldInfo do
        match field with
        | .object i _ =>
          unless i == objects do throwError "wrong object index"
          objects := objects + 1
        | .scalar size offset ty =>
          unless size == 1 && offset == scalarBytes && ty == mkConst `UInt8 do
            throwError "wrong packed Bool layout"
          scalarBytes := scalarBytes + size
        | _ => throwError "unexpected field representation"
      unless layout.ctorInfo.size == objects && layout.ctorInfo.usize == 0
          && layout.ctorInfo.ssize == scalarBytes do throwError "wrong field count"
  logInfo "native-data-caches-ok"
"#;
    let consumer = r#"import WriterData
@[noinline] def unwrapWriterNat (value : WriterWrapper) : Nat :=
  match value with | .mk n => n
@[noinline] def unwrapWriterString (value : WriterStringWrapper) : String :=
  match value with | .mk s => s
@[noinline] def unwrapWriterBool (value : WriterBoolWrapper) : Bool :=
  match value with | .mk b => b

@[noinline] def recursiveDepth : WriterRecursive → Nat
  | .stop => 0
  | .next tail => recursiveDepth tail + 1

@[noinline] def recursiveTail (value : WriterRecursive) : WriterRecursive :=
  match value with
  | .stop => .stop
  | .next tail => tail

@[noinline] def heapSummary : WriterRecursiveHeap → Nat × Nat
  | .leaf n s => (n, s.length)
  | .node left flag right =>
    let left := heapSummary left
    let right := heapSummary right
    (left.1 + right.1 + (if flag then 1 else 0), left.2 + right.2)

@[noinline] def heapFlagAfter (f : WriterRecursiveHeap → WriterRecursiveHeap)
    (value : WriterRecursiveHeap) : Bool :=
  match f value with
  | .leaf _ _ => false
  | .node _ flag _ => flag

@[noinline] def firstDepth : WriterRecursiveFirst → Nat
  | .next tail _ _ => firstDepth tail + 1
  | .stop => 0

@[noinline] def firstPayload (value : WriterRecursiveFirst) : Nat :=
  match value with
  | .next _ flag n => if flag then n else 0
  | .stop => 0

#eval (unwrapWriterNat (.mk 37), unwrapWriterString (.mk "native wrapper"), unwrapWriterBool (.mk true))
#eval
  let list := WriterRecursive.next (.next .stop)
  let leaf := WriterRecursiveHeap.leaf 18446744073709551616 "shared"
  let tree := WriterRecursiveHeap.node leaf true (.node leaf false leaf)
  let first := WriterRecursiveFirst.next .stop true 18446744073709551616
  let second := WriterRecursiveFirst.next first false 7
  ((recursiveDepth list, recursiveDepth (recursiveTail list), recursiveDepth .stop),
    (heapSummary tree, heapFlagAfter (fun t => .node t true t) leaf, heapSummary leaf),
    (firstDepth .stop, firstDepth second, firstPayload first, firstPayload second))
"#;
    std::fs::write(directory.join("Reader.lean"), reader).unwrap();
    let run = |bytes: Vec<u8>| {
        std::fs::write(directory.join("WriterData.olean"), bytes).unwrap();
        Command::new(lean)
            .current_dir(directory)
            .env("LEAN_PATH", directory)
            .args(["-j", "1", "Reader.lean"])
            .output()
            .unwrap()
    };
    let positive = run(native_module(constants, imports, data, aux_recursors));
    assert!(
        positive.status.success(),
        "native compiler-cache reader: {}\n{}",
        String::from_utf8_lossy(&positive.stdout),
        String::from_utf8_lossy(&positive.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&positive.stdout).trim(),
        "native-data-caches-ok"
    );
    // Compile ordinary downstream code in its own process and import context.
    // The producer supplies logical declarations and native metadata only;
    // the pin compiles this consumer, including its recursive function bodies.
    assert!(!directory.join("WriterData.ir").exists());
    std::fs::write(directory.join("Consumer.lean"), consumer).unwrap();
    let consumed = Command::new(lean)
        .current_dir(directory)
        .env("LEAN_PATH", directory)
        .args(["-j", "1", "Consumer.lean"])
        .output()
        .unwrap();
    assert!(
        consumed.status.success(),
        "native compiler-data consumer: {}\n{}",
        String::from_utf8_lossy(&consumed.stdout),
        String::from_utf8_lossy(&consumed.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&consumed.stdout).trim(),
        "(37, \"native wrapper\", true)\n((2, 1, 0), ((55340232221128654849, 18), true, 18446744073709551616, 6), 0, 2, 18446744073709551616, 0)",
        "fresh pin consumer must construct, fold and project the native wrapper and recursive layouts"
    );
    // Rebuild a coherent graph without WriterMixed's cache rows. Do not build
    // then discard encoded objects: the writer's complete region audit must
    // still account for every allocation in these counterfactual artifacts.
    let absent: Vec<_> = data
        .iter()
        .filter(|row| row.name != name("WriterMixed"))
        .cloned()
        .collect();
    let missing_bytes = native_module(constants, imports, &absent, aux_recursors);
    for (index, query) in [
        "hasTrivialStructure? ``WriterMixed",
        "hasTrivialImpureStructure? ``WriterMixed",
        "getOtherDeclMonoType ``WriterMixed",
        "nameToImpureType ``WriterMixed",
        "getCtorLayout ``WriterMixed.text",
    ]
    .iter()
    .enumerate()
    {
        std::fs::write(directory.join("Reader.lean"), format!(
            "import Lean\nimport WriterData\nopen Lean Elab Command Compiler LCNF\nrun_cmd liftCoreM do\n  let _ ← {query}\n  logInfo \"unexpected missing-row success\"\n",
        )).unwrap();
        let missing = run(missing_bytes.clone());
        assert!(
            !missing.status.success(),
            "missing compiler map {index} was accepted"
        );
        assert!(
            String::from_utf8_lossy(&missing.stdout).contains("was not compiled"),
            "missing map {index} failed for an unrelated reason: {}\n{}",
            String::from_utf8_lossy(&missing.stdout),
            String::from_utf8_lossy(&missing.stderr)
        );
    }
    let mut altered = data.to_vec();
    altered
        .iter_mut()
        .find(|row| row.name == name("WriterMixed"))
        .unwrap()
        .carrier = IrType::UInt8;
    std::fs::write(directory.join("Reader.lean"), reader).unwrap();
    let altered = run(native_module(constants, imports, &altered, aux_recursors));
    assert!(!altered.status.success());
    assert!(
        String::from_utf8_lossy(&altered.stdout).contains("wrong impure carrier"),
        "changed carrier was not observed: {}\n{}",
        String::from_utf8_lossy(&altered.stdout),
        String::from_utf8_lossy(&altered.stderr)
    );
}

#[test]
fn erased_fields_keep_source_indices_without_consuming_runtime_slots() {
    use fln_env::constants::{AxiomVal, ConstantVal};
    let mut predicate = AxiomVal {
        base: ConstantVal {
            name: name("Fact"),
            level_params: Vec::new(),
            type_: Expr::sort(Level::zero()),
        },
        is_unsafe: false,
    };
    let fact = Expr::const_(name("Fact"), vec![]);
    let nat = Expr::const_(name("Nat"), vec![]);
    let (family, mut constants) = closed_family(
        "ProofFirst",
        false,
        vec![vec![fact.clone(), nat.clone(), fact.clone()]],
    );
    assert!(project_closed(&family, &constants).is_none());
    // An absent declaration cannot justify erasure.
    assert!(
        CompilerData::from_inductive_metadata(
            &family,
            |n| constants.iter().find(|c| c.name() == n),
            |_| Ok::<_, ()>(()),
        )
        .unwrap()
        .is_none()
    );
    constants.push(ConstantInfo::Axiom(predicate.clone()));
    let find = |n: &Name| constants.iter().find(|c| c.name() == n);
    let mut work = 0;
    let row = CompilerData::from_inductive_metadata(&family, find, |amount| {
        work += amount;
        Ok::<_, ()>(())
    })
    .unwrap()
    .unwrap();
    assert_eq!(row.unboxed_field(), Some(&IrType::TObject));
    assert_eq!(row.trivial.as_ref().unwrap().index, 1);
    assert_eq!(row.trivial.as_ref().unwrap().mono_type, nat);
    assert_eq!(
        row.constructors[0].fields,
        [IrType::Erased, IrType::TObject, IrType::Erased]
    );
    // Running out during the traversal must not yield a partial layout.
    let mut remaining = work - 1;
    assert_eq!(
        CompilerData::from_inductive_metadata(&family, find, |amount| {
            remaining = remaining.checked_sub(amount).ok_or("spent")?;
            Ok::<_, &str>(())
        })
        .unwrap_err(),
        "spent"
    );

    // A function returning Prop is not a proof until fully applied.
    predicate.base.type_ = Expr::forall_e(
        name("x"),
        nat,
        Expr::sort(Level::zero()),
        BinderInfo::Default,
    );
    constants[1] = ConstantInfo::Axiom(predicate);
    let mut find = |n: &Name| constants.iter().find(|c| c.name() == n);
    assert!(!proof_domain(&fact, &[], 0, &mut find, &mut |_| Ok::<_, ()>(())).unwrap());
    let applied = Expr::app(fact, Expr::const_(name("Nat.zero"), vec![]));
    assert!(proof_domain(&applied, &[], 0, &mut find, &mut |_| Ok::<_, ()>(())).unwrap());
}

#[test]
fn method_projection_distinguishes_types_values_and_saturated_parameters() {
    let mut scope = vec![MethodBinder::Unary, MethodBinder::Type, MethodBinder::Value];
    let project = |ty: &Expr, scope: &mut Vec<_>| {
        method_mono(
            ty,
            scope,
            0,
            &mut |_| None,
            &mut |_| Ok::<_, ()>(()),
            &mut BTreeSet::new(),
        )
        .unwrap()
    };
    let var = |i| Expr::bvar(i).unwrap();
    let any = Expr::const_(name("lcAny"), vec![]);
    assert_eq!(project(&var(1), &mut scope), Some(any.clone()));
    assert_eq!(project(&Expr::app(var(2), var(1)), &mut scope), Some(any));
    for ty in [
        var(0),
        var(2),
        var(3),
        Expr::app(var(0), var(1)),
        Expr::app(var(1), var(1)),
        Expr::app(Expr::app(var(2), var(1)), var(1)),
        Expr::sort(Level::zero()),
    ] {
        assert!(project(&ty, &mut scope).is_none(), "{ty:?}");
    }
    let arrow = |domain, body| Expr::forall_e(name("x"), domain, body, BinderInfo::Default);
    let dependent = arrow(var(1), var(0));
    assert!(project(&dependent, &mut scope).is_none());
    let mut remaining = 2usize;
    assert_eq!(
        method_mono(
            &dependent,
            &mut scope,
            0,
            &mut |_| None,
            &mut |work| {
                remaining = remaining.checked_sub(work).ok_or("budget")?;
                Ok(())
            },
            &mut BTreeSet::new(),
        ),
        Err("budget")
    );
    assert_eq!(scope.len(), 3);
    // The bound applies to domains as well as to a long return telescope.
    let deep = (0..64).fold(var(1), |domain, _| arrow(domain, var(2)));
    assert!(project(&deep, &mut scope).is_none());
}

#[test]
fn callback_fields_keep_their_mono_types_without_widening_runtime_layouts() {
    let constant = |n| Expr::const_(name(n), vec![]);
    let arrow = |domain, body| Expr::forall_e(name("x"), domain, body, BinderInfo::Default);
    for scalar in [
        "Nat", "String", "Bool", "Int", "UInt8", "UInt16", "UInt32", "UInt64", "USize", "Float",
        "Float32",
    ] {
        let callback = arrow(constant(scalar), constant(scalar));
        let (family, constants) =
            closed_family("WriterCallback", false, vec![vec![callback.clone()]]);
        let find = |n: &Name| constants.iter().find(|c| c.name() == n);
        assert!(
            CompilerData::from_inductive(&family, find, |_| Ok::<_, ()>(()))
                .unwrap()
                .is_none(),
            "{scalar}: metadata cannot authorize the native runtime ABI"
        );
        let data = CompilerData::from_inductive_metadata(&family, find, |_| Ok::<_, ()>(()))
            .unwrap()
            .unwrap_or_else(|| panic!("missing callback metadata for {scalar}"));
        assert_eq!(data.carrier, IrType::Object);
        assert_eq!(data.constructors[0].fields, [IrType::Object]);
        assert_eq!(data.trivial.as_ref().unwrap().mono_type, callback);
        assert_eq!(data.trivial.as_ref().unwrap().index, 0);
    }

    // Quantifying over Type makes this closed record live in Type 1.
    let polymorphic = Expr::forall_e(
        name("α"),
        Expr::sort(Level::one()),
        arrow(Expr::bvar(0).unwrap(), Expr::bvar(1).unwrap()),
        BinderInfo::Implicit,
    );
    let (mut family, constants) =
        closed_family("WriterPolyCallback", false, vec![vec![polymorphic]]);
    family.base.type_ = Expr::sort(Level::one().succ().unwrap());
    let find = |n: &Name| constants.iter().find(|c| c.name() == n);
    assert!(
        CompilerData::from_inductive(&family, find, |_| Ok::<_, ()>(()))
            .unwrap()
            .is_none()
    );
    let data = CompilerData::from_inductive_metadata(&family, find, |_| Ok::<_, ()>(()))
        .unwrap()
        .expect("closed Type 1 callback metadata");
    assert_eq!(data.carrier, IrType::TObject);
    assert_eq!(data.constructors[0].fields, [IrType::TObject]);
    assert_eq!(
        data.trivial.as_ref().unwrap().mono_type,
        Expr::forall_e(
            name("α"),
            constant("lcErased"),
            arrow(constant("lcAny"), constant("lcAny")),
            BinderInfo::Implicit,
        )
    );

    let nested = arrow(arrow(constant("Nat"), constant("String")), constant("Bool"));
    let (family, constants) = closed_family(
        "WriterCallbackChoice",
        false,
        vec![
            vec![],
            vec![constant("Bool"), nested.clone(), constant("Nat")],
        ],
    );
    let data = CompilerData::from_inductive_metadata(
        &family,
        |n| constants.iter().find(|c| c.name() == n),
        |_| Ok::<_, ()>(()),
    )
    .unwrap()
    .unwrap();
    assert_eq!(data.carrier, IrType::TObject);
    assert!(data.trivial.is_none());
    assert_eq!(
        data.constructors[1].fields,
        [IrType::UInt8, IrType::Object, IrType::TObject]
    );
    let ExprNode::ForallE { body, .. } = data.constructors[1].mono_type.node() else {
        panic!("missing flag binder");
    };
    let ExprNode::ForallE { binder_type, .. } = body.node() else {
        panic!("missing callback binder");
    };
    assert_eq!(binder_type, &nested);

    // An ordinary callback must not turn dependent or recursive function
    // payloads into an invented layout. Those need a separate projection.
    for callback in [
        arrow(constant("Nat"), Expr::bvar(0).unwrap()),
        arrow(constant("Nat"), constant("WriterUnsupportedCallback")),
        arrow(constant("Nat"), Expr::sort(Level::one())),
    ] {
        let (family, constants) =
            closed_family("WriterUnsupportedCallback", true, vec![vec![callback]]);
        assert!(
            CompilerData::from_inductive_metadata(
                &family,
                |n| constants.iter().find(|c| c.name() == n),
                |_| Ok::<_, ()>(()),
            )
            .unwrap()
            .is_none()
        );
    }
}

#[test]
fn callback_metadata_matches_pin_and_compiles_fresh_downstream_calls() {
    let source = r#"import Init.Core
structure WriterNatCallback where
  run : Nat → Nat
structure WriterTextCallback where
  run : String → String
structure WriterBoolCallback where
  run : Bool → Bool
structure WriterIntCallback where
  run : Int → Int
structure WriterU8Callback where
  run : UInt8 → UInt8
structure WriterU16Callback where
  run : UInt16 → UInt16
structure WriterU32Callback where
  run : UInt32 → UInt32
structure WriterU64Callback where
  run : UInt64 → UInt64
structure WriterUSizeCallback where
  run : USize → USize
structure WriterFloatCallback where
  run : Float → Float
structure WriterFloat32Callback where
  run : Float32 → Float32
structure WriterMixedCallback where
  enabled : Bool
  run : Nat → Nat
  accepts : String → Bool
  count : Nat
inductive WriterCallbackChoice where
  | empty
  | call (run : Nat → String)
structure WriterPolyCallback where
  run : {α : Type} → α → α
inductive WriterKey where
  | empty
  | next (n : Nat) (parent : WriterKey)
structure WriterKeyMethods where
  test : WriterKey → Bool
  change : WriterKey → WriterKey
class WriterRender (α : Type) where
  render : α → String
structure WriterDependentCallback where
  Carrier : Type
  run : Carrier → Carrier
inductive WriterRecursiveCallback where
  | node (children : Nat → WriterRecursiveCallback)
"#;
    let Some((lean, directory, bytes)) = fixture_for(source) else {
        return;
    };
    let view = OleanView::parse(&bytes).unwrap();
    let constants = DeclDecoder::new(&view, WalkBudget::default())
        .decode_module_constants()
        .unwrap();
    let find = |n: &Name| constants.iter().find(|info| info.name() == n);
    let mut data = Vec::new();
    let mut keep = BTreeSet::new();
    for family in [
        "WriterNatCallback",
        "WriterTextCallback",
        "WriterBoolCallback",
        "WriterIntCallback",
        "WriterU8Callback",
        "WriterU16Callback",
        "WriterU32Callback",
        "WriterU64Callback",
        "WriterUSizeCallback",
        "WriterFloatCallback",
        "WriterFloat32Callback",
        "WriterMixedCallback",
        "WriterCallbackChoice",
        "WriterPolyCallback",
        "WriterKeyMethods",
        "WriterRender",
    ] {
        let Some(ConstantInfo::Induct(ind)) = find(&name(family)) else {
            panic!("missing pin callback family {family}");
        };
        assert!(
            CompilerData::from_inductive(ind, find, |_| Ok::<_, ()>(()))
                .unwrap()
                .is_none(),
            "{family}: callback metadata must not widen native FIR layouts"
        );
        let row = CompilerData::from_inductive_metadata(ind, find, |_| Ok::<_, ()>(()))
            .unwrap()
            .unwrap_or_else(|| panic!("missing callback compiler caches for {family}"));
        keep.insert(ind.base.name.clone());
        keep.extend(ind.ctors.iter().cloned());
        data.push(row);
    }
    let key = find(&name("WriterKey"))
        .and_then(|info| match info {
            ConstantInfo::Induct(ind) => Some(ind),
            _ => None,
        })
        .expect("missing callback argument family");
    keep.insert(key.base.name.clone());
    keep.extend(key.ctors.iter().cloned());
    data.push(
        CompilerData::from_inductive_metadata(key, find, |_| Ok::<_, ()>(()))
            .unwrap()
            .unwrap(),
    );
    for family in ["WriterDependentCallback", "WriterRecursiveCallback"] {
        let Some(ConstantInfo::Induct(ind)) = find(&name(family)) else {
            panic!("missing pin control {family}");
        };
        assert!(
            CompilerData::from_inductive_metadata(ind, find, |_| Ok::<_, ()>(()))
                .unwrap()
                .is_none(),
            "{family}: dependent and recursive callback layouts remain unsupported"
        );
    }

    let native = encode(
        &SourceMetadata {
            compiler_data: data.clone(),
            ..SourceMetadata::default()
        },
        WriteBudget::default(),
    )
    .unwrap();
    let native = OleanView::parse(&native.bytes)
        .unwrap()
        .extension_payloads(WalkBudget::default(), 16 << 20)
        .unwrap();
    let actual = view
        .extension_payloads(WalkBudget::default(), 16 << 20)
        .unwrap();
    let expected = maps(&actual, &keep);
    assert_eq!(
        expected.iter().map(BTreeMap::len).collect::<Vec<_>>(),
        [17, 17, 36, 17, 19]
    );
    assert_eq!(maps(&native, &keep), expected);

    let module = view.module_data(WalkBudget::default()).unwrap();
    let auxiliary_tags = actual
        .iter()
        .find(|block| block.name == name(layout::AUX_RECURSOR_EXTENSION))
        .unwrap();
    let auxiliary = crate::source_extensions::decode(
        std::slice::from_ref(auxiliary_tags),
        crate::source_extensions::DecodeLimits::default(),
    )
    .unwrap()
    .aux_recursors;
    let consumer = r#"import WriterData
@[noinline] def useNat (value : WriterNatCallback) : Nat :=
  match value with | .mk f => f 41
@[noinline] def useText (value : WriterTextCallback) : String :=
  match value with | .mk f => f "callback"
@[noinline] def useChoice (value : WriterCallbackChoice) : String :=
  match value with
  | .empty => "empty"
  | .call f => f 7
@[noinline] def useMixed (value : WriterMixedCallback) : Nat :=
  match value with
  | .mk enabled run accepts count =>
    if enabled then run count else if accepts "x" then 1 else 0
@[noinline] def usePoly (value : WriterPolyCallback) : Nat :=
  match value with | .mk f => f (37 : Nat)
@[noinline] def useRender (value : WriterRender Nat) : String :=
  match value with | .mk f => f 9
@[noinline] def useKey (value : WriterKeyMethods) : Bool :=
  match value with | .mk test change => test (change .empty)

#eval useNat (.mk (fun n => n + 1))
#eval useText (.mk (fun s => s ++ "!"))
#eval useChoice (.call (fun n => toString n))
#eval useChoice .empty
#eval useMixed (.mk true (fun n => n + 5) (fun _ => true) 7)
#eval usePoly (.mk (fun {_} x => x))
#eval useRender (.mk (fun n => toString n))
#eval useKey (.mk (fun | .empty => false | .next _ _ => true) (fun k => .next 42 k))
"#;
    std::fs::write(directory.join("CallbackConsumer.lean"), consumer).unwrap();
    assert!(
        !directory.join("WriterData.ir").exists(),
        "the consumer must use newly constructed metadata, not producer code"
    );
    let run = || {
        Command::new(&lean)
            .current_dir(&directory)
            .env("LEAN_PATH", &directory)
            .args(["-j", "1", "CallbackConsumer.lean"])
            .output()
            .unwrap()
    };
    let reference = run();
    assert!(
        reference.status.success(),
        "pin callback consumer: {}\n{}",
        String::from_utf8_lossy(&reference.stdout),
        String::from_utf8_lossy(&reference.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&reference.stdout).trim(),
        "42\n\"callback!\"\n\"7\"\n\"empty\"\n12\n37\n\"9\"\ntrue"
    );
    std::fs::write(
        directory.join("WriterData.olean"),
        native_module(&constants, &module.imports, &data, &auxiliary),
    )
    .unwrap();
    let native = run();
    assert!(
        native.status.success(),
        "native callback compiler-data consumer: {}\n{}",
        String::from_utf8_lossy(&native.stdout),
        String::from_utf8_lossy(&native.stderr)
    );
    assert_eq!(native.stdout, reference.stdout);

    // An otherwise identical native artifact without the callback's caches
    // must reproduce the strict imported-inductive refusal.
    data.retain(|row| row.name != name("WriterNatCallback"));
    std::fs::write(
        directory.join("WriterData.olean"),
        native_module(&constants, &module.imports, &data, &auxiliary),
    )
    .unwrap();
    let missing = run();
    assert!(!missing.status.success());
    assert!(
        String::from_utf8_lossy(&missing.stdout).contains("was not compiled"),
        "missing callback caches must fail for their own reason: {}\n{}",
        String::from_utf8_lossy(&missing.stdout),
        String::from_utf8_lossy(&missing.stderr)
    );
}

#[test]
fn polymorphic_coercion_methods_match_the_five_pinned_caches() {
    let Some(root) = std::env::var_os("FLN_REFERENCE_LIB").map(PathBuf::from) else {
        assert_ne!(std::env::var("FLN_REQUIRE_REFERENCE").as_deref(), Ok("1"));
        eprintln!("SKIP: coercion metadata comparison requires FLN_REFERENCE_LIB");
        return;
    };
    let prelude = std::fs::read(root.join("Init/Prelude.olean")).unwrap();
    let bytes = std::fs::read(root.join("Init/Coe.olean")).unwrap();
    let view = OleanView::parse(&bytes).unwrap();
    let mut constants =
        DeclDecoder::new(&OleanView::parse(&prelude).unwrap(), WalkBudget::default())
            .decode_module_constants()
            .unwrap();
    constants.extend(
        DeclDecoder::new(&view, WalkBudget::default())
            .decode_module_constants()
            .unwrap(),
    );
    let find = |n: &Name| constants.iter().find(|info| info.name() == n);
    let mut metadata = SourceMetadata::default();
    let mut keep = BTreeSet::new();
    for family in [
        "Coe", "CoeTC", "CoeOut", "CoeOTC", "CoeHead", "CoeHTC", "CoeTail", "CoeHTCT",
    ] {
        let Some(ConstantInfo::Induct(ind)) = find(&name(family)) else {
            panic!("missing pinned coercion {family}");
        };
        assert!(
            CompilerData::from_inductive(ind, find, |_| Ok::<_, ()>(()))
                .unwrap()
                .is_none()
        );
        let data = CompilerData::from_inductive_metadata(ind, find, |_| Ok::<_, ()>(()))
            .unwrap()
            .unwrap_or_else(|| panic!("no metadata for {family}"));
        metadata.compiler_data.push(data);
        keep.insert(ind.base.name.clone());
        keep.extend(ind.ctors.iter().cloned());
        if matches!(family, "Coe" | "CoeOut" | "CoeHead" | "CoeTail") {
            let absent = name("semiOutParam");
            assert!(
                CompilerData::from_inductive_metadata(
                    ind,
                    |n| find(n).filter(|info| info.name() != &absent),
                    |_| Ok::<_, ()>(()),
                )
                .unwrap()
                .is_none()
            );
        }
    }
    let encoded = encode(&metadata, WriteBudget::default()).unwrap();
    let native = OleanView::parse(&encoded.bytes)
        .unwrap()
        .extension_payloads(WalkBudget::default(), 64 << 20)
        .unwrap();
    let pin = view
        .extension_payloads(WalkBudget::default(), 64 << 20)
        .unwrap();
    let expected = maps(&pin, &keep);
    assert_eq!(
        expected.iter().map(BTreeMap::len).collect::<Vec<_>>(),
        [8, 8, 16, 8, 8]
    );
    assert_eq!(maps(&native, &keep), expected);
}

#[test]
fn prelude_metadata_matches_five_real_caches_without_widening_fir() {
    let Some(root) = std::env::var_os("FLN_REFERENCE_LIB").map(PathBuf::from) else {
        assert_ne!(std::env::var("FLN_REQUIRE_REFERENCE").as_deref(), Ok("1"));
        eprintln!("SKIP: Prelude compiler map comparison requires FLN_REFERENCE_LIB");
        return;
    };
    let bytes = std::fs::read(root.join("Init/Prelude.olean")).unwrap();
    let view = OleanView::parse(&bytes).unwrap();
    let constants = DeclDecoder::new(&view, WalkBudget::default())
        .decode_module_constants()
        .unwrap();
    let find = |n: &Name| constants.iter().find(|info| info.name() == n);
    // A declaration spelling optParam that no longer returns its first
    // argument must not cause the defaulted parser field to be projected.
    let parser = find(&name("Lean.ParserDescr"))
        .and_then(|c| match c {
            ConstantInfo::Induct(ind) => Some(ind),
            _ => None,
        })
        .expect("missing pin parser family");
    let mut opt = find(&name("optParam"))
        .and_then(|c| match c {
            ConstantInfo::Defn(def) => Some(def.clone()),
            _ => None,
        })
        .expect("missing pin optParam");
    opt.value = Expr::const_(name("Bool"), vec![]);
    let forged = ConstantInfo::Defn(opt);
    let action = Expr::app(
        Expr::const_(name("Lean.MacroM"), vec![]),
        Expr::const_(name("Bool"), vec![]),
    );
    assert!(CompilerData::is_boxed_reader_state(&action, find, |_| Ok::<_, ()>(())).unwrap());
    assert_eq!(
        CompilerData::is_boxed_reader_state(&action, find, |_| Err("budget")).unwrap_err(),
        "budget"
    );
    // Same names and arities cannot stand in for the actual transformers.
    let transformer = |n: &str| {
        find(&name(n))
            .and_then(|info| match info {
                ConstantInfo::Defn(d) => Some(d),
                _ => None,
            })
            .expect("missing Prelude transformer")
    };
    for (changed, other) in [("ReaderT", "EStateM"), ("EStateM", "ReaderT")] {
        let mut replaced = transformer(changed).clone();
        replaced.value = transformer(other).value.clone();
        let replacement = ConstantInfo::Defn(replaced);
        assert!(
            !CompilerData::is_boxed_reader_state(
                &action,
                |n| if n == replacement.name() {
                    Some(&replacement)
                } else {
                    find(n)
                },
                |_| Ok::<_, ()>(()),
            )
            .unwrap()
        );
    }
    let Some(ConstantInfo::Induct(syntax)) = find(&name("Lean.Syntax")) else {
        panic!("missing nested Syntax family");
    };
    assert!(nested_tagged_field(syntax, &mut { find }, &mut |_| Ok::<_, ()>(())).unwrap());
    let Some(ConstantInfo::Defn(methods)) = find(&name("Lean.Macro.MethodsRef")) else {
        panic!("missing MethodsRef body");
    };
    assert!(abstract_field(methods, &mut { find }));
    let mut replaced = methods.clone();
    replaced.base = find(&name("Lean.Macro.MethodsRefPointed"))
        .unwrap()
        .constant_val()
        .clone();
    let transparent = ConstantInfo::Defn(replaced);
    assert!(!abstract_field(methods, &mut |n| {
        if n == transparent.name() {
            Some(&transparent)
        } else {
            find(n)
        }
    }));
    assert!(
        CompilerData::from_inductive_metadata(
            parser,
            |n| if n == forged.name() {
                Some(&forged)
            } else {
                find(n)
            },
            |_| Ok::<_, ()>(()),
        )
        .unwrap()
        .is_none()
    );
    let mut keep = BTreeSet::new();
    let mut data = Vec::new();
    for family in [
        "Nat",
        "String",
        "List",
        "Option",
        "Prod",
        "Except",
        "Decidable",
        "Subtype",
        "Fin",
        "ULift",
        "Lean.ParserDescr",
        "Lean.MacroScopesView",
        "Lean.Macro.Context",
        "Lean.Macro.Exception",
        "Lean.Macro.State",
        "EStateM.Result",
        "Lean.Macro.Methods",
        "Bind",
        "Pure",
        "Functor",
        "Seq",
        "SeqLeft",
        "SeqRight",
        "Applicative",
        "Monad",
        "MonadLiftT",
        "MonadLift",
        "MonadFunctor",
        "PUnit",
        "BEq",
        "Add",
        "HAdd",
        "NatPow",
        "OrElse",
    ] {
        let Some(ConstantInfo::Induct(ind)) = find(&name(family)) else {
            panic!("missing pin inductive {family}");
        };
        assert!(
            CompilerData::from_inductive(ind, find, |_| Ok::<_, ()>(()))
                .unwrap()
                .is_none()
        );
        let row = CompilerData::from_inductive_metadata(ind, find, |_| Ok::<_, ()>(())).unwrap();
        assert!(row.is_some(), "missing compiler caches for {family}");
        data.push(row.unwrap());
        keep.insert(ind.base.name.clone());
        keep.extend(ind.ctors.iter().cloned());
        assert_eq!(
            CompilerData::from_inductive_metadata(ind, find, |_| Err("budget")).unwrap_err(),
            "budget"
        );
        // Remove one dependency at a time, including transitive parents.
        let required: &[&str] = match family {
            "String" => &["ByteArray", "ByteArray.IsValidUTF8"],
            "Lean.MacroScopesView" => &["Lean.MacroScope", "Lean.Name", "List.cons"],
            "Lean.Macro.Methods" => &[
                "Lean.MacroM",
                "ReaderT",
                "EStateM",
                "EStateM.Result.ok",
                "Lean.Macro.Context",
                "Lean.Macro.State",
                "Lean.Macro.Exception",
                "Lean.Syntax.atom",
                "Prod.mk",
                "Lean.Name",
            ],
            "Lean.Macro.Context" => &[
                "Lean.Macro.MethodsRef",
                "Lean.Macro.MethodsRefPointed",
                "NonemptyType.type",
                "Subtype.val",
                "Lean.Syntax.missing",
                "Lean.Syntax.atom",
            ],
            "Monad" => &[
                "Bind",
                "Applicative",
                "Pure.mk",
                "Seq",
                "Unit",
                "PUnit",
                "PUnit.unit",
            ],
            "HAdd" => &["outParam"],
            "MonadLift" => &["semiOutParam"],
            _ => &[],
        };
        for absent in required {
            let absent = name(absent);
            assert!(
                CompilerData::from_inductive_metadata(
                    ind,
                    |n| find(n).filter(|info| info.name() != &absent),
                    |_| Ok::<_, ()>(()),
                )
                .unwrap()
                .is_none(),
                "{family} projected without {absent:?}"
            );
        }
    }
    // Indexed inductives and unsupported runtime carriers remain excluded.
    for family in ["Array", "ByteArray", "Eq"] {
        let Some(ConstantInfo::Induct(ind)) = find(&name(family)) else {
            panic!("missing pin control {family}");
        };
        assert!(
            CompilerData::from_inductive_metadata(ind, find, |_| Ok::<_, ()>(()))
                .unwrap()
                .is_none(),
            "{family}"
        );
    }
    let metadata = SourceMetadata {
        compiler_data: data,
        ..Default::default()
    };
    let encoded = encode(&metadata, WriteBudget::default()).unwrap();
    let native = OleanView::parse(&encoded.bytes)
        .unwrap()
        .extension_payloads(WalkBudget::default(), 64 << 20)
        .unwrap();
    let pin = view
        .extension_payloads(WalkBudget::default(), 64 << 20)
        .unwrap();
    let expected = maps(&pin, &keep);
    assert_eq!(
        expected.iter().map(BTreeMap::len).collect::<Vec<_>>(),
        [34, 34, 86, 34, 52]
    );
    assert_eq!(maps(&native, &keep), expected);
}

#[test]
fn compiler_data_maps_match_the_actual_pin_and_refuse_unsupported_layouts() {
    let Some((lean, directory, bytes)) = fixture() else {
        return;
    };
    let view = OleanView::parse(&bytes).unwrap();
    let constants = DeclDecoder::new(&view, WalkBudget::default())
        .decode_module_constants()
        .unwrap();
    let data = projection(&constants);
    let actual_names: BTreeSet<_> = data.iter().map(|row| row.name.clone()).collect();
    let expected_names: BTreeSet<_> = [
        "WriterEnum",
        "WriterSingleton",
        "WriterMixed",
        "WriterRecord",
        "WriterHeap",
        "WriterBinders",
        "WriterScalar",
        "WriterInterleaved",
        "WriterAllBools",
        "WriterScalarSum",
        "WriterScalarHeap",
        "WriterRecursive",
        "WriterRecursiveHeap",
        "WriterRecursiveFirst",
        "WriterRecursiveOnly",
        "WriterWrapper",
        "WriterStringWrapper",
        "WriterBoolWrapper",
    ]
    .into_iter()
    .map(name)
    .collect();
    assert_eq!(actual_names, expected_names);
    let keep: BTreeSet<_> = data
        .iter()
        .flat_map(|row| {
            std::iter::once(row.name.clone())
                .chain(row.constructors.iter().map(|ctor| ctor.name.clone()))
        })
        .collect();
    let metadata = SourceMetadata {
        compiler_data: data.clone(),
        ..SourceMetadata::default()
    };
    let encoded = encode(&metadata, WriteBudget::default()).unwrap();
    let native_view = OleanView::parse(&encoded.bytes).unwrap();
    let native = native_view
        .extension_payloads(WalkBudget::default(), 4 * 1024 * 1024)
        .unwrap();
    let actual = view
        .extension_payloads(WalkBudget::default(), 4 * 1024 * 1024)
        .unwrap();
    assert_eq!(maps(&native, &keep), maps(&actual, &keep));
    let module = view.module_data(WalkBudget::default()).unwrap();
    assert!(
        !module.is_module,
        "this wire fixture is a standalone logical module"
    );
    let auxiliary_tags = actual
        .iter()
        .find(|block| block.name == name(layout::AUX_RECURSOR_EXTENSION))
        .unwrap();
    let source_metadata = crate::source_extensions::decode(
        std::slice::from_ref(auxiliary_tags),
        crate::source_extensions::DecodeLimits::default(),
    )
    .unwrap();
    for wrapper in ["WriterWrapper", "WriterStringWrapper", "WriterBoolWrapper"] {
        assert!(
            source_metadata
                .aux_recursors
                .contains(&Name::str(name(wrapper), "casesOn"))
        );
    }
    assert_live_readers(
        &lean,
        &directory,
        &constants,
        &module.imports,
        &data,
        &source_metadata.aux_recursors,
    );
    let ConstantInfo::Induct(inductive) = constants
        .iter()
        .find(|constant| constant.name() == &name("WriterMixed"))
        .unwrap()
    else {
        unreachable!()
    };
    assert!(
        CompilerData::from_inductive(
            inductive,
            |name| constants.iter().find(|constant| constant.name() == name),
            |_| Err("work limit"),
        )
        .is_err(),
        "resource exhaustion is not unsupported-data filtering"
    );
    let duplicate = SourceMetadata {
        compiler_data: vec![data[0].clone(), data[0].clone()],
        ..SourceMetadata::default()
    };
    assert!(matches!(
        encode(&duplicate, WriteBudget::default()),
        Err(WriteError::Contract { .. })
    ));
    assert!(matches!(
        encode(
            &metadata,
            WriteBudget {
                max_objects: 1,
                ..WriteBudget::default()
            }
        ),
        Err(WriteError::Budget { .. })
    ));
}

const COMPUTED_SOURCE: &str = r#"import Init.Core
inductive WriterComputed where
  | empty
  | node (number : Nat) (text : String) (small : UInt16) (word : UInt32)
      (tail : WriterComputed)
with
  @[computed_field] flag : WriterComputed → Bool
    | .empty => false
    | .node _ _ _ _ _ => true
  @[computed_field] hash : WriterComputed → UInt64
    | .empty => 0
    | .node number _ _ _ _ => UInt64.ofNat number
  @[computed_field] memo : WriterComputed → String
    | .empty => ""
    | .node _ text _ _ _ => text

inductive WriterComputedFunction where
  | empty
  | node (callback : Nat → Nat)
with
  @[computed_field] size : WriterComputedFunction → Nat
    | .empty => 0
    | .node _ => 1
"#;

fn computed_projection(constants: &[ConstantInfo], family: &str) -> Vec<CompilerData> {
    let logical_name = name(family);
    let ConstantInfo::Induct(logical) = constants
        .iter()
        .find(|info| info.name() == &logical_name)
        .unwrap()
    else {
        panic!("missing computed logical family {family}");
    };
    [logical_name.clone(), Name::str(logical_name, "_impl")]
        .into_iter()
        .filter_map(|key| {
            let ConstantInfo::Induct(inductive) =
                constants.iter().find(|info| info.name() == &key).unwrap()
            else {
                panic!("missing computed family {key:?}");
            };
            CompilerData::from_computed_inductive(
                inductive,
                logical,
                |key| constants.iter().find(|info| info.name() == key),
                |_| Ok::<_, ()>(()),
            )
            .unwrap()
        })
        .collect()
}

fn assert_exact_computed_maps(
    bytes: &[u8],
    family: &str,
) -> (Vec<ConstantInfo>, Vec<CompilerData>) {
    let view = OleanView::parse(bytes).unwrap();
    let constants = DeclDecoder::new(&view, WalkBudget::default())
        .decode_module_constants()
        .unwrap();
    let data = computed_projection(&constants, family);
    assert_eq!(data.len(), 2, "both logical and implementation caches");
    let keep = data
        .iter()
        .flat_map(|row| {
            std::iter::once(row.name.clone())
                .chain(row.constructors.iter().map(|ctor| ctor.name.clone()))
        })
        .collect();
    let native = encode(
        &SourceMetadata {
            compiler_data: data.clone(),
            ..SourceMetadata::default()
        },
        WriteBudget::default(),
    )
    .unwrap();
    let native = OleanView::parse(&native.bytes)
        .unwrap()
        .extension_payloads(WalkBudget::default(), 16 << 20)
        .unwrap();
    let actual = view
        .extension_payloads(WalkBudget::default(), 16 << 20)
        .unwrap();
    assert_eq!(maps(&native, &keep), maps(&actual, &keep), "{family}");
    (constants, data)
}

#[test]
fn computed_compiler_data_matches_pin_and_fresh_recursive_scalar_consumers() {
    let Some((lean, directory, bytes)) = fixture_for(COMPUTED_SOURCE) else {
        return;
    };
    let (constants, data) = assert_exact_computed_maps(&bytes, "WriterComputed");
    assert!(computed_projection(&constants, "WriterComputedFunction").is_empty());
    // Metadata support must not widen the native runtime ABI classifier.
    for row in &data {
        let ConstantInfo::Induct(inductive) = constants
            .iter()
            .find(|info| info.name() == row.name())
            .unwrap()
        else {
            unreachable!();
        };
        assert!(
            CompilerData::from_inductive(
                inductive,
                |key| constants.iter().find(|info| info.name() == key),
                |_| Ok::<_, ()>(()),
            )
            .unwrap()
            .is_none()
        );
    }
    let ConstantInfo::Induct(logical) = constants
        .iter()
        .find(|info| info.name() == &name("WriterComputed"))
        .unwrap()
    else {
        unreachable!();
    };
    assert!(
        CompilerData::from_computed_inductive(
            logical,
            logical,
            |key| constants.iter().find(|info| info.name() == key),
            |_| Err("work limit"),
        )
        .is_err(),
        "resource exhaustion must not become an absent layout"
    );
    // Lean.Name follows the same logical/implementation split but is purposely
    // excluded from the ordinary runtime classifier. Compare its real Prelude
    // metadata too, including both recursive object carriers and UInt64 caches.
    let prelude = lean
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("lib/lean/Init/Prelude.olean");
    assert_exact_computed_maps(&std::fs::read(prelude).unwrap(), "Lean.Name");

    let view = OleanView::parse(&bytes).unwrap();
    let module = view.module_data(WalkBudget::default()).unwrap();
    let blocks = view
        .extension_payloads(WalkBudget::default(), 16 << 20)
        .unwrap();
    let auxiliary_tags = blocks
        .iter()
        .find(|block| block.name == name(layout::AUX_RECURSOR_EXTENSION))
        .unwrap();
    let metadata =
        crate::source_extensions::decode(std::slice::from_ref(auxiliary_tags), Default::default())
            .unwrap();
    let reader = r#"import Lean
import WriterData
open Lean Elab Command Compiler LCNF
run_cmd liftCoreM do
  for n in [``WriterComputed, ``WriterComputed._impl] do
    unless (← hasTrivialStructure? n).isNone && (← hasTrivialImpureStructure? n).isNone do
      throwError "unexpected trivial computed family"
    unless (← getOtherDeclMonoType n) == mkConst `lcErased do
      throwError "wrong computed mono type"
    unless (← nameToImpureType n) == mkConst `tobj do
      throwError "wrong computed family carrier"
  let layout ← getCtorLayout ``WriterComputed.node._impl
  unless layout.ctorInfo.size == 4 && layout.ctorInfo.usize == 0 && layout.ctorInfo.ssize == 15 do
    throwError "wrong computed allocation size"
  match layout.fieldInfo.toList with
  | [.scalar 1 14 b, .scalar 8 0 h, .object 0 memo, .object 1 n,
      .object 2 text, .scalar 2 12 small, .scalar 4 8 word, .object 3 tail] =>
    unless b == mkConst `UInt8 && h == mkConst `UInt64 && memo == mkConst `obj &&
        n == mkConst `tobj && text == mkConst `obj && small == mkConst `UInt16 &&
        word == mkConst `UInt32 && tail == mkConst `tobj do
      throwError "wrong computed field carriers"
  | _ => throwError "wrong computed scalar offsets"
  logInfo "computed-native-caches-ok"
"#;
    let run = |source: &str, rows: &[CompilerData]| {
        std::fs::write(directory.join("Reader.lean"), source).unwrap();
        std::fs::write(
            directory.join("WriterData.olean"),
            native_module(&constants, &module.imports, rows, &metadata.aux_recursors),
        )
        .unwrap();
        Command::new(&lean)
            .current_dir(&directory)
            .env("LEAN_PATH", &directory)
            .args(["-j", "1", "Reader.lean"])
            .output()
            .unwrap()
    };
    let positive = run(reader, &data);
    assert!(positive.status.success(), "{positive:?}");
    assert_eq!(
        String::from_utf8_lossy(&positive.stdout).trim(),
        "computed-native-caches-ok"
    );
    assert!(!directory.join("WriterData.ir").exists());
    // Fresh downstream code allocates and matches the implementation directly.
    // This isolates compiler-cache interoperability from executable replacement
    // IR, which this metadata-only fixture deliberately does not supply.
    let consumer = r#"import WriterData
@[noinline] def originalNumber (value : WriterComputed) : Nat :=
  match value with
  | WriterComputed.empty => 0
  | WriterComputed.node number _ _ _ _ => number
@[noinline] def inspectCache (value : WriterComputed._impl) :
    Bool × Nat × String × Nat × String × Nat × Nat × Nat :=
  match value with
  | WriterComputed.empty._impl => (false, 0, "", 0, "", 0, 0, 0)
  | WriterComputed.node._impl flag hash memo number text small word tail =>
      (flag, hash.toNat, memo, number, text, small.toNat, word.toNat, originalNumber tail)
#eval
  let tail := WriterComputed.node 18446744073709551616 "tail" 512 70000 .empty
  inspectCache (WriterComputed.node._impl true 1234567890123456789 "cache"
    18446744073709551616 "payload" 513 70001 tail)
#eval inspectCache (WriterComputed.node._impl false 7 "other" 11 "second" 9 10 .empty)
"#;
    let consumed = run(consumer, &data);
    assert!(consumed.status.success(), "{consumed:?}");
    assert_eq!(
        String::from_utf8_lossy(&consumed.stdout).trim(),
        "(true, 1234567890123456789, \"cache\", 18446744073709551616, \"payload\", 513, 70001, 18446744073709551616)\n(false, 7, \"other\", 11, \"second\", 9, 10, 0)"
    );
    let missing: Vec<_> = data
        .iter()
        .filter(|row| row.name() != &name("WriterComputed._impl"))
        .cloned()
        .collect();
    let absent = run(reader, &missing);
    assert!(
        !absent.status.success(),
        "missing implementation caches accepted"
    );
    assert!(String::from_utf8_lossy(&absent.stdout).contains("was not compiled"));
    let mut altered = data.clone();
    altered
        .iter_mut()
        .find(|row| row.name() == &name("WriterComputed._impl"))
        .unwrap()
        .constructors[1]
        .fields
        .swap(0, 1);
    let mutant = run(reader, &altered);
    assert!(!mutant.status.success(), "reordered scalar caches accepted");
    assert!(String::from_utf8_lossy(&mutant.stdout).contains("wrong computed scalar offsets"));
}
