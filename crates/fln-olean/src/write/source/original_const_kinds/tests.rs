//! Wire and budget tests; these metadata rows do not admit declarations.
use super::*;
use crate::region::{OleanView, OpaqueExtensionBlock, WalkBudget};
use crate::source_extensions::{
    self, DecodeError, DecodeLimits, OriginalConstKind, OriginalConstKindEntry,
};
use fln_rt::convert::{Conversion, inject_name};
use fln_rt::region::{audit, compact, materialize};

fn n(text: &str) -> Name {
    Name::from_components(text.split('.'))
}

fn input() -> ModuleWriteInput<'static> {
    ModuleWriteInput {
        is_module: true,
        imports: &[],
        constants: &[],
        extra_const_names: &[],
    }
}

fn header(version: u8) -> OleanWriteHeader<'static> {
    OleanWriteHeader {
        version,
        flags: 1,
        lean_version: crate::format::PIN_TAG.strip_prefix('v').unwrap(),
        githash: crate::format::PIN_COMMIT,
        base_addr: 2 * crate::format::REGION_ALIGN as u64,
    }
}

fn kinds() -> [(OriginalConstKind, usize); 8] {
    [
        (OriginalConstKind::Defn, layout::ORIGINAL_CONST_KIND_DEFN),
        (OriginalConstKind::Thm, layout::ORIGINAL_CONST_KIND_THM),
        (OriginalConstKind::Axiom, layout::ORIGINAL_CONST_KIND_AXIOM),
        (
            OriginalConstKind::Opaque,
            layout::ORIGINAL_CONST_KIND_OPAQUE,
        ),
        (OriginalConstKind::Quot, layout::ORIGINAL_CONST_KIND_QUOT),
        (
            OriginalConstKind::Induct,
            layout::ORIGINAL_CONST_KIND_INDUCT,
        ),
        (OriginalConstKind::Ctor, layout::ORIGINAL_CONST_KIND_CTOR),
        (
            OriginalConstKind::Recursor,
            layout::ORIGINAL_CONST_KIND_RECURSOR,
        ),
    ]
}

fn metadata() -> SourceMetadata {
    SourceMetadata {
        original_const_kinds: kinds()
            .into_iter()
            .enumerate()
            .rev()
            .map(|(index, (kind, _))| OriginalConstKindEntry {
                declaration: Name::num(n("Kinds.original"), index as u64),
                kind,
            })
            .collect(),
        ..SourceMetadata::default()
    }
}

fn blocks(bytes: &[u8]) -> Vec<OpaqueExtensionBlock> {
    OleanView::parse(bytes)
        .unwrap()
        .extension_payloads(WalkBudget::default(), 1 << 20)
        .unwrap()
}

fn wire(declaration: &Name, kind: Obj) -> Vec<u8> {
    let mut fields = (0..layout::PROD_POINTERS)
        .map(|_| Obj::mk_nat(0))
        .collect::<Vec<_>>();
    fields[layout::PROD_FST] = inject_name(declaration);
    fields[layout::PROD_SND] = kind;
    compact(&Obj::mk_ctor(0, fields, &[]), 0).unwrap()
}

#[test]
fn all_original_kinds_have_the_extracted_wire_tags_and_quick_order() {
    let metadata = metadata();
    let mut expected = metadata.original_const_kinds.clone();
    expected.sort_by(|left, right| left.declaration.quick_cmp(&right.declaration));
    for version in [2, 3] {
        let encoded = encode_module_with_source_metadata(
            input(),
            &metadata,
            header(version),
            WriteBudget::default(),
        )
        .unwrap();
        let blocks = blocks(&encoded.bytes);
        let selected = blocks
            .iter()
            .find(|block| block.name == original_const_kind_extension_name())
            .expect("original-kind-only metadata must not be dropped by the empty-namespace path");
        assert_eq!(selected.entries.len(), expected.len());
        let mut conversion = Conversion::new();
        for (payload, expected) in selected.entries.iter().zip(&expected) {
            let object = materialize(payload, 0).unwrap();
            assert!(!object.is_scalar());
            assert_eq!(object.obj_tag(), 0);
            assert_eq!(usize::from(object.header().other), layout::PROD_POINTERS);
            assert_eq!(
                conversion
                    .project_name(&object.try_ctor_child(layout::PROD_FST).unwrap())
                    .unwrap(),
                expected.declaration,
            );
            let kind = object.try_ctor_child(layout::PROD_SND).unwrap();
            assert!(kind.is_scalar());
            let extracted = kinds()
                .into_iter()
                .find(|(kind, _)| *kind == expected.kind)
                .unwrap()
                .1;
            assert_eq!(kind.unbox(), extracted);
        }
        let decoded = source_extensions::decode(&blocks, DecodeLimits::default()).unwrap();
        assert_eq!(decoded.original_const_kinds, expected);
        assert!(decoded.uninterpreted.is_empty());
        assert!(decoded.meta.is_empty());
        assert!(decoded.decl_meta.is_empty());

        let exact = WriteBudget {
            max_bytes: encoded.report.file_bytes,
            max_objects: encoded.report.runtime_objects,
        };
        assert_eq!(
            encode_module_with_source_metadata(input(), &metadata, header(version), exact)
                .unwrap()
                .bytes,
            encoded.bytes,
        );
        for budget in [
            WriteBudget {
                max_bytes: exact.max_bytes - 1,
                ..exact
            },
            WriteBudget {
                max_objects: exact.max_objects - 1,
                ..exact
            },
        ] {
            assert!(matches!(
                encode_module_with_source_metadata(input(), &metadata, header(version), budget),
                Err(WriteError::Budget { .. }),
            ));
        }
    }
}

#[test]
fn original_kind_rows_share_exact_decoder_budgets() {
    let encoded =
        encode_module_with_source_metadata(input(), &metadata(), header(3), WriteBudget::default())
            .unwrap();
    let blocks = blocks(&encoded.bytes);
    let entries: Vec<_> = blocks.iter().flat_map(|block| &block.entries).collect();
    let limits = DecodeLimits {
        max_entries: entries.len(),
        max_bytes: entries.iter().map(|entry| entry.len()).sum(),
        max_objects: entries
            .iter()
            .map(|entry| audit(entry, 0).unwrap().objects)
            .sum(),
        ..DecodeLimits::default()
    };
    let expected = source_extensions::decode(&blocks, DecodeLimits::default()).unwrap();
    assert_eq!(
        source_extensions::decode(&blocks, limits).unwrap(),
        expected
    );
    for exhausted in [
        DecodeLimits {
            max_entries: limits.max_entries - 1,
            ..limits
        },
        DecodeLimits {
            max_bytes: limits.max_bytes - 1,
            ..limits
        },
        DecodeLimits {
            max_objects: limits.max_objects - 1,
            ..limits
        },
    ] {
        assert!(matches!(
            source_extensions::decode(&blocks, exhausted),
            Err(DecodeError::Limit { .. }),
        ));
    }
}

#[test]
fn malformed_unknown_duplicate_and_unsorted_kinds_refuse_the_whole_map() {
    let first = n("First");
    let second = n("Second");
    let mut names = [first, second];
    names.sort_by(Name::quick_cmp);
    let valid = wire(&names[0], Obj::mk_nat(layout::ORIGINAL_CONST_KIND_DEFN));
    let bad_rows = [
        wire(&names[1], Obj::mk_nat(usize::MAX >> 1)),
        wire(&names[1], inject_name(&n("NotAnEnum"))),
        wire(
            &Name::anonymous(),
            Obj::mk_nat(layout::ORIGINAL_CONST_KIND_DEFN),
        ),
        wire(&names[0], Obj::mk_nat(layout::ORIGINAL_CONST_KIND_THM)),
    ];
    for invalid in bad_rows {
        assert!(matches!(
            source_extensions::decode(
                &[OpaqueExtensionBlock {
                    name: original_const_kind_extension_name(),
                    entries: vec![valid.clone(), invalid],
                }],
                DecodeLimits::default(),
            ),
            Err(DecodeError::Shape { .. }),
        ));
    }
    assert!(matches!(
        source_extensions::decode(
            &[OpaqueExtensionBlock {
                name: original_const_kind_extension_name(),
                entries: vec![
                    wire(&names[1], Obj::mk_nat(layout::ORIGINAL_CONST_KIND_THM)),
                    valid,
                ],
            }],
            DecodeLimits::default(),
        ),
        Err(DecodeError::Shape { .. }),
    ));
    let mut duplicate = metadata();
    duplicate
        .original_const_kinds
        .push(duplicate.original_const_kinds[0].clone());
    let mut anonymous = metadata();
    anonymous.original_const_kinds[0].declaration = Name::anonymous();
    for malformed in [duplicate, anonymous] {
        assert!(matches!(
            encode_module_with_source_metadata(
                input(),
                &malformed,
                header(3),
                WriteBudget::default()
            ),
            Err(WriteError::Contract { .. }),
        ));
    }
}

#[test]
fn the_private_extension_identity_requires_its_numeric_component() {
    let actual = original_const_kind_extension_name();
    let displayed = actual.to_display_string();
    let rendered = Name::from_components(displayed.split('.'));
    assert_ne!(actual, rendered);
    let block = OpaqueExtensionBlock {
        name: rendered.clone(),
        entries: vec![wire(
            &n("Owner.definition"),
            Obj::mk_nat(layout::ORIGINAL_CONST_KIND_DEFN),
        )],
    };
    let decoded = source_extensions::decode(&[block], DecodeLimits::default()).unwrap();
    assert!(decoded.original_const_kinds.is_empty());
    assert_eq!(decoded.uninterpreted, [rendered]);
}
