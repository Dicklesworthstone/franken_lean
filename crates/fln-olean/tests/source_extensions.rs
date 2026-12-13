//! The actual pinned Prelude journals, plus hostile captured-entry mutations.
#![forbid(unsafe_code)]
use fln_core::expr::{Literal, NatLit};
use fln_core::name::Name;
use fln_olean::region::{OleanView, OpaqueExtensionBlock, WalkBudget};
use fln_olean::source_extensions::{
    DecodeError, DecodeLimits, DiscrTreeKey, InlineKind, ReducibilityStatus, SimpKind,
    SourceExtensions, decode,
};
use fln_rt::convert::inject_name;
use fln_rt::obj::Obj;
use fln_rt::region::{compact, materialize};
use std::sync::OnceLock;

fn n(text: &str) -> Name {
    Name::from_components(text.split('.'))
}
fn blocks() -> &'static Vec<OpaqueExtensionBlock> {
    static BLOCKS: OnceLock<Vec<OpaqueExtensionBlock>> = OnceLock::new();
    BLOCKS.get_or_init(|| {
        let public = include_bytes!("../../fln-conformance/fixtures/tag_attributes/prelude.olean");
        let server =
            include_bytes!("../../fln-conformance/fixtures/tag_attributes/prelude.olean.server");
        let private =
            include_bytes!("../../fln-conformance/fixtures/tag_attributes/prelude.olean.private");
        OleanView::parse_with_dependencies(private, &[public, server])
            .unwrap()
            .extension_payloads(WalkBudget::default(), 32 << 20)
            .unwrap()
    })
}
fn entry(extension: &str) -> Obj {
    materialize(
        &blocks()
            .iter()
            .find(|b| b.name == n(extension))
            .unwrap()
            .entries[0],
        0,
    )
    .unwrap()
}
fn one(extension: &str, object: &Obj) -> Vec<OpaqueExtensionBlock> {
    vec![OpaqueExtensionBlock {
        name: n(extension),
        entries: vec![compact(object, 0).unwrap()],
    }]
}
fn read(blocks: &[OpaqueExtensionBlock]) -> Result<SourceExtensions, DecodeError> {
    decode(blocks, DecodeLimits::default())
}

#[test]
fn decoding_in_phases_keeps_one_byte_object_and_entry_budget() {
    use fln_olean::source_extensions::{DEFEQ_EXTENSION, Decoder};
    let first = one(DEFEQ_EXTENSION, &inject_name(&n("first")));
    let second = one(DEFEQ_EXTENSION, &inject_name(&n("second")));
    let bytes = first[0].entries[0].len();
    let objects = fln_rt::region::audit(&first[0].entries[0], 0)
        .unwrap()
        .objects;
    for (max_bytes, max_objects, max_entries, resource) in [
        (bytes, u64::MAX, 2, "payload bytes"),
        (usize::MAX, objects, 2, "objects"),
        (usize::MAX, u64::MAX, 1, "entries"),
    ] {
        let mut decoder = Decoder::new(DecodeLimits {
            max_bytes,
            max_objects,
            max_entries,
            max_indices: 0,
            max_keys: 0,
            ..DecodeLimits::default()
        });
        let decoded = decoder.decode(&first).unwrap();
        assert_eq!(decoded.defeq, [n("first")]);
        assert!(matches!(
            decoder.decode(&second),
            Err(DecodeError::Limit { resource: actual }) if actual == resource
        ));
        assert!(decoder.decode(&[]).unwrap_err().is_resource());
    }
}

#[test]
fn malformed_incremental_decode_cannot_publish_a_later_batch() {
    use fln_olean::source_extensions::{DEFEQ_EXTENSION, Decoder};
    let mut decoder = Decoder::new(DecodeLimits::default());
    let malformed = one(DEFEQ_EXTENSION, &Obj::mk_nat(7));
    assert!(!decoder.decode(&malformed).unwrap_err().is_resource());
    let valid = one(DEFEQ_EXTENSION, &inject_name(&n("valid")));
    assert!(matches!(
        decoder.decode(&valid),
        Err(DecodeError::Shape {
            detail: "source-extension decoder reused after refusal"
        })
    ));
}

#[test]
fn real_prelude_decodes_class_outputs_instance_order_and_defaults() {
    let decoded = read(blocks()).unwrap();
    assert_eq!(
        (
            decoded.classes.len(),
            decoded.instances.len(),
            decoded.defaults.len()
        ),
        (75, 151, 18)
    );
    let addition = decoded
        .classes
        .iter()
        .find(|row| row.name == n("HAdd"))
        .unwrap();
    assert_eq!(addition.out_params, [2]);
    assert_eq!(addition.out_level_params, [2]);
    let beq = decoded
        .instances
        .iter()
        .find(|row| row.declaration == n("instBEqOfDecidableEq"))
        .unwrap();
    assert_eq!(beq.priority, 500);
    assert_eq!(beq.synth_order, [1]);
    assert!(beq.scope.is_none());
    let conjunction = decoded
        .instances
        .iter()
        .find(|row| row.declaration == n("instDecidableAnd"))
        .unwrap();
    assert_eq!(conjunction.synth_order, [2, 3]);
    assert!(decoded.defaults.iter().any(|row| row.class == n("OfNat")));
    // `export Decidable (isTrue isFalse decide)` (vendored src/Init/Prelude.lean)
    // is decoded, not reported as an uninterpreted extension.
    assert!(!decoded.uninterpreted.contains(&n("Lean.aliasExtension")));
    for name in ["isTrue", "isFalse", "decide"] {
        assert!(
            decoded.aliases.iter().any(|row| row.alias == n(name)
                && row.declaration == Name::from_components(["Decidable", name])),
            "the Prelude exports {name} as Decidable.{name}"
        );
    }
    // `protectedExt` (vendored src/Lean/Modifiers.lean) is decoded too. The pinned
    // `lean` (v4.36.0) reports `(protectedExt.getModuleEntries env idx).size` = 623 for
    // Init.Prelude, and `isProtected` true for the first five names below and
    // false for the last four.
    assert!(!decoded.uninterpreted.contains(&n("Lean.protectedExt")));
    assert_eq!(decoded.protected.len(), 623);
    for name in [
        "Nat.add",
        "Nat.lt_irrefl",
        "Nat.le_refl",
        "Nat.zero.elim",
        "Lean.SourceInfo.none",
    ] {
        assert!(decoded.protected.contains(&n(name)), "{name} is protected");
    }
    for name in ["Nat.pred", "Nat.succ", "Nat.ble", "Nat.le.refl"] {
        assert!(
            !decoded.protected.contains(&n(name)),
            "{name} is not protected"
        );
    }
    // The pin writes each module's tags sorted by `Name.quickLt`
    // (`mkTagDeclarationExtension`'s `toArrayFn`) and binary-searches them in
    // `isTagged`. Its 611 entries are strictly ascending under fln_core's
    // `quick_lt`, so FrankenLean's writer can produce an array the pin can search.
    assert!(
        decoded
            .protected
            .windows(2)
            .all(|pair| pair[0].quick_lt(&pair[1])),
        "the pin's protected entries are in Name.quickLt order"
    );
    assert!(
        decoded
            .instances
            .iter()
            .all(|row| !row.value.has_expr_mvar() && !row.value.has_level_mvar())
    );
}

#[test]
fn real_computed_field_tags_preserve_the_prelude_name_getter() {
    use fln_olean::source_extensions::COMPUTED_FIELD_EXTENSION;
    let decoded = read(blocks()).unwrap();
    assert_eq!(decoded.computed_fields, vec![n("Lean.Name.hash")]);
    assert!(!decoded.uninterpreted.contains(&n(COMPUTED_FIELD_EXTENSION)));
}

/// The pinned Reference reports 317 auxRecExt entries for Init.Prelude. Unlike
/// the general isAuxRecursor query, the journal itself does not include Eq.ndrec:
/// that declaration is one of the pin's three explicit legacy exceptions.
#[test]
fn real_auxiliary_tags_roundtrip_in_the_pins_binary_search_order() {
    use fln_olean::write::source::{SourceMetadata, encode_module_with_source_metadata};
    use fln_olean::write::{ModuleWriteInput, OleanWriteHeader, WriteBudget};
    let decoded = read(blocks()).unwrap();
    assert!(!decoded.uninterpreted.contains(&n("Lean.auxRecExt")));
    assert_eq!(decoded.aux_recursors.len(), 317);
    for name in ["Nat.recOn", "Nat.casesOn", "Nat.brecOn", "Nat.below"] {
        assert!(decoded.aux_recursors.contains(&n(name)), "{name}");
    }
    for name in ["Nat.add", "Eq.ndrec"] {
        assert!(!decoded.aux_recursors.contains(&n(name)), "{name}");
    }
    assert!(
        decoded
            .aux_recursors
            .windows(2)
            .all(|pair| pair[0].quick_lt(&pair[1]))
    );
    let mut supplied = decoded.aux_recursors.clone();
    supplied.reverse();
    for version in fln_olean::format::OLEAN_ACCEPTED_VERSIONS {
        let encoded = encode_module_with_source_metadata(
            ModuleWriteInput {
                is_module: false,
                imports: &[],
                constants: &[],
                extra_const_names: &[],
            },
            &SourceMetadata {
                aux_recursors: supplied.clone(),
                ..SourceMetadata::default()
            },
            OleanWriteHeader {
                version: *version,
                flags: 1,
                lean_version: fln_olean::format::PIN_TAG.strip_prefix('v').unwrap(),
                githash: fln_olean::format::PIN_COMMIT,
                base_addr: 2 * fln_olean::format::REGION_ALIGN as u64,
            },
            WriteBudget::default(),
        )
        .unwrap();
        let view = OleanView::parse(&encoded.bytes).unwrap();
        let actual = view
            .extension_payloads(WalkBudget::default(), 4 << 20)
            .unwrap();
        let actual = read(&actual).unwrap();
        assert_eq!(actual.aux_recursors, decoded.aux_recursors);
        assert!(actual.uninterpreted.is_empty());
    }
}

/// The pinned compiler reports these exact Prelude rows, including the first
/// source-bootstrap blocker at sorryAx.
#[test]
fn real_never_extract_tags_roundtrip_in_the_pins_binary_search_order() {
    use fln_olean::source_extensions::NEVER_EXTRACT_EXTENSION;
    use fln_olean::write::source::{SourceMetadata, encode_module_with_source_metadata};
    use fln_olean::write::{ModuleWriteInput, OleanWriteHeader, WriteBudget};
    let decoded = read(blocks()).unwrap();
    assert!(!decoded.uninterpreted.contains(&n(NEVER_EXTRACT_EXTENSION)));
    assert_eq!(
        decoded.never_extract,
        [n("sorryAx"), n("panicCore"), n("panic")]
    );
    assert!(
        decoded
            .never_extract
            .windows(2)
            .all(|pair| pair[0].quick_lt(&pair[1]))
    );
    let mut supplied = decoded.never_extract.clone();
    supplied.reverse();
    for version in fln_olean::format::OLEAN_ACCEPTED_VERSIONS {
        let encoded = encode_module_with_source_metadata(
            ModuleWriteInput {
                is_module: false,
                imports: &[],
                constants: &[],
                extra_const_names: &[],
            },
            &SourceMetadata {
                never_extract: supplied.clone(),
                ..SourceMetadata::default()
            },
            OleanWriteHeader {
                version: *version,
                flags: 1,
                lean_version: fln_olean::format::PIN_TAG.strip_prefix('v').unwrap(),
                githash: fln_olean::format::PIN_COMMIT,
                base_addr: 2 * fln_olean::format::REGION_ALIGN as u64,
            },
            WriteBudget::default(),
        )
        .unwrap();
        let actual = OleanView::parse(&encoded.bytes)
            .unwrap()
            .extension_payloads(WalkBudget::default(), 4 << 20)
            .unwrap();
        let actual = read(&actual).unwrap();
        assert_eq!(actual.never_extract, decoded.never_extract);
        assert!(actual.uninterpreted.is_empty());
    }
}

#[test]
fn real_match_pattern_tags_roundtrip_in_the_pins_binary_search_order() {
    use fln_olean::source_extensions::MATCH_PATTERN_EXTENSION;
    use fln_olean::write::source::{SourceMetadata, encode_module_with_source_metadata};
    use fln_olean::write::{ModuleWriteInput, OleanWriteHeader, WriteBudget};

    let decoded = read(blocks()).unwrap();
    assert!(!decoded.uninterpreted.contains(&n(MATCH_PATTERN_EXTENSION)));
    // These exact definitions are marked together in the pinned Prelude.
    for declaration in [
        "Nat.add",
        "Add.add",
        "HAdd.hAdd",
        "Neg.neg",
        "Mul.mul",
        "HMul.hMul",
        "Inv.inv",
    ] {
        assert!(
            decoded.match_patterns.contains(&n(declaration)),
            "{declaration}"
        );
    }
    assert!(!decoded.match_patterns.contains(&n("Nat.succ")));
    assert!(
        decoded
            .match_patterns
            .windows(2)
            .all(|pair| pair[0].quick_lt(&pair[1]))
    );
    let mut supplied = decoded.match_patterns.clone();
    supplied.reverse();
    for version in fln_olean::format::OLEAN_ACCEPTED_VERSIONS {
        let encoded = encode_module_with_source_metadata(
            ModuleWriteInput {
                is_module: false,
                imports: &[],
                constants: &[],
                extra_const_names: &[],
            },
            &SourceMetadata {
                match_patterns: supplied.clone(),
                ..SourceMetadata::default()
            },
            OleanWriteHeader {
                version: *version,
                flags: 1,
                lean_version: fln_olean::format::PIN_TAG.strip_prefix('v').unwrap(),
                githash: fln_olean::format::PIN_COMMIT,
                base_addr: 2 * fln_olean::format::REGION_ALIGN as u64,
            },
            WriteBudget::default(),
        )
        .unwrap();
        let actual = OleanView::parse(&encoded.bytes)
            .unwrap()
            .extension_payloads(WalkBudget::default(), 4 << 20)
            .unwrap();
        let actual = read(&actual).unwrap();
        assert_eq!(actual.match_patterns, decoded.match_patterns);
        assert!(actual.uninterpreted.is_empty());
    }
}

#[test]
fn match_pattern_decode_refuses_anonymous_duplicate_and_non_name_rows() {
    use fln_olean::source_extensions::MATCH_PATTERN_EXTENSION;
    let valid = one(MATCH_PATTERN_EXTENSION, &inject_name(&n("Palette.red")));
    assert_eq!(read(&valid).unwrap().match_patterns, [n("Palette.red")]);
    for object in [inject_name(&Name::anonymous()), Obj::mk_nat(7)] {
        assert!(
            !read(&one(MATCH_PATTERN_EXTENSION, &object))
                .unwrap_err()
                .is_resource()
        );
    }
    let mut repeated = valid;
    let duplicate = repeated[0].entries[0].clone();
    repeated[0].entries.push(duplicate);
    assert!(!read(&repeated).unwrap_err().is_resource());
}

#[test]
fn never_extract_decode_refuses_anonymous_duplicate_and_non_name_rows() {
    use fln_olean::source_extensions::NEVER_EXTRACT_EXTENSION;
    let valid = one(NEVER_EXTRACT_EXTENSION, &inject_name(&n("Effect.call")));
    let decoded = read(&valid).unwrap();
    assert_eq!(decoded.never_extract, [n("Effect.call")]);
    assert!(decoded.uninterpreted.is_empty());
    for object in [inject_name(&Name::anonymous()), Obj::mk_nat(7)] {
        assert!(
            !read(&one(NEVER_EXTRACT_EXTENSION, &object))
                .unwrap_err()
                .is_resource()
        );
    }
    let mut repeated = valid;
    let duplicate = repeated[0].entries[0].clone();
    repeated[0].entries.push(duplicate);
    assert!(!read(&repeated).unwrap_err().is_resource());
}

#[test]
fn coe_decl_tags_roundtrip_sorted_and_separate_from_printer_metadata() {
    use fln_olean::source_extensions::{COE_DECL_EXTENSION, CoeEntry, CoeFnKind};
    use fln_olean::write::source::{SourceMetadata, encode_module_with_source_metadata};
    use fln_olean::write::{ModuleWriteInput, OleanWriteHeader, WriteBudget, WriteError};

    let names = vec![
        n("Wrapper.expand"),
        Name::num(n("Generated"), 7),
        n("Other.expand"),
    ];
    let mut sorted = names.clone();
    sorted.sort_by(Name::quick_cmp);
    let input = ModuleWriteInput {
        is_module: false,
        imports: &[],
        constants: &[],
        extra_const_names: &[],
    };
    for version in fln_olean::format::OLEAN_ACCEPTED_VERSIONS {
        let header = OleanWriteHeader {
            version: *version,
            flags: 1,
            lean_version: fln_olean::format::PIN_TAG.strip_prefix('v').unwrap(),
            githash: fln_olean::format::PIN_COMMIT,
            base_addr: 2 * fln_olean::format::REGION_ALIGN as u64,
        };
        for printer in [false, true] {
            let coercions: Vec<_> = printer
                .then(|| CoeEntry {
                    declaration: names[0].clone(),
                    num_args: 1,
                    coercee: 0,
                    kind: CoeFnKind::Coe,
                })
                .into_iter()
                .collect();
            let encoded = encode_module_with_source_metadata(
                input,
                &SourceMetadata {
                    coe_decls: names.clone(),
                    coercions: coercions.clone(),
                    ..SourceMetadata::default()
                },
                header,
                WriteBudget::default(),
            )
            .unwrap();
            let blocks = OleanView::parse(&encoded.bytes)
                .unwrap()
                .extension_payloads(WalkBudget::default(), 1 << 20)
                .unwrap();
            assert!(
                blocks
                    .iter()
                    .any(|block| block.name == n(COE_DECL_EXTENSION))
            );
            let decoded = read(&blocks).unwrap();
            assert_eq!(decoded.coe_decls, sorted);
            assert_eq!(decoded.coercions, coercions);
            assert!(decoded.uninterpreted.is_empty());
        }
        for invalid in [
            vec![Name::anonymous()],
            vec![names[0].clone(), names[0].clone()],
        ] {
            assert!(matches!(
                encode_module_with_source_metadata(
                    input,
                    &SourceMetadata {
                        coe_decls: invalid,
                        ..SourceMetadata::default()
                    },
                    header,
                    WriteBudget::default(),
                ),
                Err(WriteError::Contract { .. })
            ));
        }
    }
}

#[test]
fn tagged_return_tags_use_private_name_and_roundtrip_sorted() {
    use fln_olean::source_extensions::tagged_return_extension_name;
    use fln_olean::write::source::{SourceMetadata, encode_module_with_source_metadata};
    use fln_olean::write::{ModuleWriteInput, OleanWriteHeader, WriteBudget, WriteError};

    let extension = tagged_return_extension_name();
    assert_ne!(extension, n("Lean.Compiler.LCNF.taggedReturnAttr"));
    assert_ne!(extension, n(&extension.to_display_string()));
    let names = vec![
        n("Foreign.result"),
        Name::num(n("Generated"), 7),
        n("Other.call"),
    ];
    let mut sorted = names.clone();
    sorted.sort_by(Name::quick_cmp);
    // With no declarations or namespaces, only this metadata keeps the source
    // encoder active. It must not fall through to an empty ordinary module.
    let input = ModuleWriteInput {
        is_module: false,
        imports: &[],
        constants: &[],
        extra_const_names: &[],
    };
    for version in fln_olean::format::OLEAN_ACCEPTED_VERSIONS {
        let header = OleanWriteHeader {
            version: *version,
            flags: 1,
            lean_version: fln_olean::format::PIN_TAG.strip_prefix('v').unwrap(),
            githash: fln_olean::format::PIN_COMMIT,
            base_addr: 2 * fln_olean::format::REGION_ALIGN as u64,
        };
        let encoded = encode_module_with_source_metadata(
            input,
            &SourceMetadata {
                tagged_returns: names.clone(),
                ..SourceMetadata::default()
            },
            header,
            WriteBudget::default(),
        )
        .unwrap();
        let blocks = OleanView::parse(&encoded.bytes)
            .unwrap()
            .extension_payloads(WalkBudget::default(), 1 << 20)
            .unwrap();
        assert!(blocks.iter().any(|block| block.name == extension));
        let decoded = read(&blocks).unwrap();
        assert_eq!(decoded.tagged_returns, sorted);
        assert!(decoded.uninterpreted.is_empty());
        for invalid in [
            vec![Name::anonymous()],
            vec![names[0].clone(), names[0].clone()],
        ] {
            assert!(matches!(
                encode_module_with_source_metadata(
                    input,
                    &SourceMetadata {
                        tagged_returns: invalid,
                        ..SourceMetadata::default()
                    },
                    header,
                    WriteBudget::default(),
                ),
                Err(WriteError::Contract { .. })
            ));
        }
    }
}

#[test]
fn tagged_return_decode_refuses_malformed_and_exhausted_rows() {
    let block = |object: &Obj| {
        let mut blocks = one("placeholder", object);
        blocks[0].name = fln_olean::source_extensions::tagged_return_extension_name();
        blocks
    };
    let valid = block(&inject_name(&n("Foreign.result")));
    assert_eq!(read(&valid).unwrap().tagged_returns, [n("Foreign.result")]);
    for object in [inject_name(&Name::anonymous()), Obj::mk_nat(7)] {
        assert!(!read(&block(&object)).unwrap_err().is_resource());
    }
    let mut repeated = valid.clone();
    let duplicate = repeated[0].entries[0].clone();
    repeated[0].entries.push(duplicate);
    assert!(!read(&repeated).unwrap_err().is_resource());
    assert!(
        decode(
            &valid,
            DecodeLimits {
                max_entries: 0,
                ..DecodeLimits::default()
            }
        )
        .unwrap_err()
        .is_resource()
    );
}

#[test]
fn coe_decl_decode_refuses_anonymous_duplicate_non_name_and_exhausted_rows() {
    use fln_olean::source_extensions::COE_DECL_EXTENSION;
    let valid = one(COE_DECL_EXTENSION, &inject_name(&n("Coercion.expand")));
    let decoded = read(&valid).unwrap();
    assert_eq!(decoded.coe_decls, [n("Coercion.expand")]);
    assert!(decoded.coercions.is_empty());
    assert!(decoded.uninterpreted.is_empty());
    for object in [inject_name(&Name::anonymous()), Obj::mk_nat(7)] {
        assert!(
            !read(&one(COE_DECL_EXTENSION, &object))
                .unwrap_err()
                .is_resource()
        );
    }
    let mut repeated = valid.clone();
    let duplicate = repeated[0].entries[0].clone();
    repeated[0].entries.push(duplicate);
    assert!(!read(&repeated).unwrap_err().is_resource());
    assert!(
        decode(
            &valid,
            DecodeLimits {
                max_entries: 0,
                ..DecodeLimits::default()
            }
        )
        .unwrap_err()
        .is_resource()
    );
}

/// The Prelude's `reducibilityCore` entries (bead fln-gkhu), against what the
/// pinned `lean` reports through `getReducibilityStatus` for the same names:
/// instOfNatNat, Nat.add, instAddNat, instLTNat and Nat.decLt are
/// implicitReducible; inferInstance is reducible; id, OfNat.ofNat, Nat.lt and
/// Nat.le are semireducible, the default, which the pin records by absence.
#[test]
fn real_prelude_decodes_the_reducibility_status_the_pin_reports() {
    let decoded = read(blocks()).unwrap();
    assert!(!decoded.uninterpreted.contains(&n("reducibilityCore")));
    assert_eq!(decoded.reducibility.len(), 1133);
    let status = |name: &str| {
        let rows: Vec<_> = decoded
            .reducibility
            .iter()
            .filter(|row| row.declaration == n(name))
            .map(|row| row.status)
            .collect();
        assert!(rows.len() <= 1, "{name} is recorded once");
        rows.first()
            .copied()
            .unwrap_or(ReducibilityStatus::Semireducible)
    };
    for name in [
        "instOfNatNat",
        "Nat.add",
        "instAddNat",
        "instLTNat",
        "Nat.decLt",
    ] {
        assert_eq!(
            status(name),
            ReducibilityStatus::InstanceReducible,
            "{name}"
        );
    }
    assert_eq!(status("inferInstance"), ReducibilityStatus::Reducible);
    for name in ["id", "Nat.lt"] {
        assert_eq!(
            status(name),
            ReducibilityStatus::ImplicitReducible,
            "{name}"
        );
    }
    for name in ["OfNat.ofNat", "Nat.le"] {
        assert_eq!(status(name), ReducibilityStatus::Semireducible, "{name}");
    }
}

#[test]
fn extra_reducibility_decodes_the_pins_scope_wrapper_without_losing_repeated_updates() {
    let core = entry("reducibilityCore");
    let expected = read(&one("reducibilityCore", &core))
        .unwrap()
        .reducibility
        .remove(0);
    // ScopedEnvExtension.Entry.global and .scoped have the same shape as the
    // pinned instance extension, with the core pair as their entry payload.
    let global = Obj::mk_ctor(0, vec![core.clone_ref()], &[]);
    let scoped = Obj::mk_ctor(1, vec![inject_name(&n("Visible")), core.clone_ref()], &[]);
    let captured = vec![OpaqueExtensionBlock {
        name: n("reducibilityExtra"),
        entries: [&global, &scoped, &global]
            .map(|obj| compact(obj, 0).unwrap())
            .to_vec(),
    }];
    let decoded = read(&captured).unwrap();
    assert!(decoded.reducibility.is_empty());
    assert!(decoded.uninterpreted.is_empty());
    assert_eq!(decoded.reducibility_extra.len(), 3);
    assert_eq!(decoded.reducibility_extra[0], decoded.reducibility_extra[2]);
    for row in &decoded.reducibility_extra {
        assert_eq!(row.declaration, expected.declaration);
        assert_eq!(row.status, expected.status);
    }
    assert!(decoded.reducibility_extra[0].scope.is_none());
    assert_eq!(decoded.reducibility_extra[1].scope, Some(n("Visible")));
    for malformed in [
        core.clone_ref(),
        Obj::mk_nat(0),
        Obj::mk_ctor(2, vec![core.clone_ref()], &[]),
        Obj::mk_ctor(1, vec![core.clone_ref()], &[]),
        Obj::mk_ctor(1, vec![inject_name(&Name::anonymous()), core], &[]),
    ] {
        assert!(matches!(
            read(&one("reducibilityExtra", &malformed)),
            Err(DecodeError::Shape { .. })
        ));
    }
}

/// The Prelude's `Lean.Compiler.inlineAttrs` entries. Its written `@[macro_inline]` declarations
/// are the twelve the vendored `src/Init/Prelude.lean` tags (`rg -n -A2 macro_inline`), the two
/// anonymous instances under the names the pin gives them (`instDecidableAnd`,
/// `instDecidableOr`). The pin also tags the generated `T.ctorIdx` of each one-constructor type
/// (vendored `src/Lean/Meta/Constructions/CtorIdx.lean:92-93`): 91 in the Prelude. Other kinds
/// are decoded, never promoted: `Nat.add` is not tagged at all.
#[test]
fn real_prelude_decodes_the_inline_attribute_kinds() {
    let decoded = read(blocks()).unwrap();
    assert!(
        !decoded
            .uninterpreted
            .contains(&n("Lean.Compiler.inlineAttrs"))
    );
    let (constructor_indices, mut macro_inline): (Vec<_>, Vec<_>) = decoded
        .inline
        .iter()
        .filter(|row| row.kind == InlineKind::MacroInline)
        .map(|row| row.declaration.clone())
        .partition(|name| name.to_display_string().ends_with(".ctorIdx"));
    assert_eq!(constructor_indices.len(), 91);
    macro_inline.sort();
    let mut expected: Vec<_> = [
        "False.elim",
        "absurd",
        "cast",
        "dite",
        "ite",
        "instDecidableAnd",
        "instDecidableEqBool",
        "instDecidableOr",
        "cond",
        "Bool.dcond",
        "Bool.Internal.or",
        "Bool.Internal.and",
        "Option.getD",
    ]
    .map(n)
    .to_vec();
    expected.sort();
    assert_eq!(macro_inline, expected);
    assert!(
        decoded
            .inline
            .iter()
            .any(|row| row.kind != InlineKind::MacroInline),
        "the other inlining kinds are decoded too"
    );
    assert!(
        !decoded
            .inline
            .iter()
            .any(|row| row.declaration == n("Nat.add"))
    );
    // Each declaration has one kind: a repeated row is malformed.
    let row = blocks()
        .iter()
        .find(|block| block.name == n("Lean.Compiler.inlineAttrs"))
        .unwrap()
        .entries[0]
        .clone();
    let repeated = vec![OpaqueExtensionBlock {
        name: n("Lean.Compiler.inlineAttrs"),
        entries: vec![row.clone(), row],
    }];
    assert!(read(&repeated).is_err());
}

#[test]
fn companion_journals_are_cumulative_not_three_disjoint_fragments() {
    let public = include_bytes!("../../fln-conformance/fixtures/tag_attributes/prelude.olean");
    let server =
        include_bytes!("../../fln-conformance/fixtures/tag_attributes/prelude.olean.server");
    let expected = read(blocks()).unwrap();
    for (bytes, dependencies) in [
        (public.as_slice(), vec![]),
        (server.as_slice(), vec![public.as_slice()]),
    ] {
        let blocks = OleanView::parse_with_dependencies(bytes, &dependencies)
            .unwrap()
            .extension_payloads(WalkBudget::default(), 32 << 20)
            .unwrap();
        let actual = read(&blocks).unwrap();
        assert_eq!(actual.classes, expected.classes);
        assert_eq!(actual.instances, expected.instances);
        assert_eq!(actual.defaults, expected.defaults);
    }
}

#[test]
fn scope_is_retained_and_not_silently_promoted_to_global() {
    let wrapped = entry("Lean.Meta.instanceExtension");
    let original = wrapped.ctor_child(0);
    let fields = (0..5).map(|i| original.ctor_child(i)).collect();
    let scoped = Obj::mk_ctor(0, fields, &[2]);
    let scoped = Obj::mk_ctor(1, vec![inject_name(&n("Example")), scoped], &[]);
    let decoded = read(&one("Lean.Meta.instanceExtension", &scoped)).unwrap();
    assert_eq!(decoded.instances[0].scope, Some(n("Example")));
    let inconsistent = Obj::mk_ctor(1, vec![inject_name(&n("Example")), original], &[]);
    assert!(read(&one("Lean.Meta.instanceExtension", &inconsistent)).is_err());
}

#[test]
fn forged_names_shapes_and_duplicate_synthesis_indices_refuse() {
    let class = entry("Lean.classExtension");
    let wrong = Obj::mk_ctor(
        0,
        vec![
            Obj::mk_string("not a Name"),
            class.ctor_child(1),
            class.ctor_child(2),
        ],
        &[],
    );
    assert!(read(&one("Lean.classExtension", &wrong)).is_err());
    let repeated = Obj::mk_ctor(
        0,
        vec![
            class.ctor_child(0),
            Obj::mk_array(vec![Obj::mk_nat(0), Obj::mk_nat(0)]),
            class.ctor_child(2),
        ],
        &[],
    );
    assert!(read(&one("Lean.classExtension", &repeated)).is_err());
    assert!(read(&one("Lean.classExtension", &Obj::mk_nat(0))).is_err());
    let original = entry("Lean.Meta.instanceExtension").ctor_child(0);
    for (index, replacement) in [
        (3, Obj::mk_ctor(1, vec![inject_name(&n("forged"))], &[])),
        (4, Obj::mk_array(vec![Obj::mk_nat(1), Obj::mk_nat(1)])),
        (2, Obj::mk_mpz(&[1], true)),
    ] {
        let fields = (0..5)
            .map(|i| {
                if i == index {
                    replacement.clone_ref()
                } else {
                    original.ctor_child(i)
                }
            })
            .collect();
        let malformed = Obj::mk_ctor(0, vec![Obj::mk_ctor(0, fields, &[0])], &[]);
        assert!(read(&one("Lean.Meta.instanceExtension", &malformed)).is_err());
    }
}

/// A `protectedExt` entry is one `Name`. A name tagged twice (the pin tags a
/// declaration only in its own module) and a payload that is not a `Name` are
/// refused, and neither exposes the valid prefix decoded before it.
#[test]
fn protected_entries_are_names_and_a_repeat_refuses() {
    let tagged = entry("Lean.protectedExt");
    let single = one("Lean.protectedExt", &tagged);
    let decoded = read(&single).unwrap();
    assert_eq!(decoded.protected.len(), 1);
    // Source activation merges every module's entries into one block, so this is
    // also a name tagged by two modules.
    let mut repeated = single.clone();
    repeated[0].entries.push(single[0].entries[0].clone());
    assert!(matches!(read(&repeated), Err(DecodeError::Shape { .. })));
    for forged in [
        Obj::mk_string("Nat.add"),
        Obj::mk_nat(7),
        Obj::mk_ctor(0, vec![tagged.clone_ref(), tagged.clone_ref()], &[]),
    ] {
        let mut prefixed = single.clone();
        prefixed[0].entries.push(compact(&forged, 0).unwrap());
        assert!(read(&prefixed).is_err(), "a non-Name payload is refused");
    }
}

#[test]
fn auxiliary_entries_reject_duplicate_anonymous_and_non_name_payloads() {
    let tagged = entry("Lean.auxRecExt");
    let single = one("Lean.auxRecExt", &tagged);
    assert_eq!(read(&single).unwrap().aux_recursors.len(), 1);
    let mut repeated = single.clone();
    repeated[0].entries.push(single[0].entries[0].clone());
    assert!(matches!(read(&repeated), Err(DecodeError::Shape { .. })));
    for forged in [
        inject_name(&Name::anonymous()),
        Obj::mk_string("Nat.casesOn"),
        Obj::mk_nat(7),
    ] {
        let mut prefixed = single.clone();
        prefixed[0].entries.push(compact(&forged, 0).unwrap());
        assert!(read(&prefixed).is_err());
    }
    assert!(matches!(
        decode(
            &single,
            DecodeLimits {
                max_entries: 0,
                ..DecodeLimits::default()
            }
        ),
        Err(DecodeError::Limit { .. })
    ));
}

#[test]
fn selected_payloads_are_cumulatively_bounded_and_no_prefix_escapes() {
    let only = one("Lean.classExtension", &entry("Lean.classExtension"));
    for limits in [
        DecodeLimits {
            max_bytes: 0,
            ..Default::default()
        },
        DecodeLimits {
            max_objects: 0,
            ..Default::default()
        },
        DecodeLimits {
            max_entries: 0,
            ..Default::default()
        },
    ] {
        assert!(matches!(
            decode(&only, limits),
            Err(DecodeError::Limit { .. })
        ));
    }
    let mut repeated = only.clone();
    let first = repeated[0].entries[0].clone();
    repeated[0].entries.push(first);
    assert!(
        decode(
            &repeated,
            DecodeLimits {
                max_bytes: only[0].entries[0].len(),
                ..Default::default()
            }
        )
        .unwrap_err()
        .is_resource()
    );
    repeated[0].entries.push(vec![]);
    assert!(
        read(&repeated).is_err(),
        "a valid prefix is not a successful result"
    );
}

#[test]
fn extension_names_are_structural_and_duplicate_blocks_refuse() {
    let only = one("Lean.classExtension", &entry("Lean.classExtension"));
    let duplicate = vec![only[0].clone(), only[0].clone()];
    assert!(read(&duplicate).is_err());
    let mut lookalike = only;
    lookalike[0].name = Name::from_components(["Lean.classExtension"]);
    let decoded = read(&lookalike).unwrap();
    assert!(decoded.classes.is_empty());
    assert_eq!(
        decoded.uninterpreted,
        [Name::from_components(["Lean.classExtension"])]
    );
}

/// The pin's stored `DiscrTree` paths (`InstanceEntry.keys`), read back from the
/// pinned Prelude. Expected values are the pin's own: `Meta.instanceExtension`
/// state under `import Lean`, printed with `repr` per instance, and the key
/// kinds counted over every instance whose module is `Init.Prelude`.
#[test]
fn real_prelude_instance_keys_are_the_pins_paths() {
    let decoded = read(blocks()).unwrap();
    let keys = |name: &str| {
        decoded
            .instances
            .iter()
            .find(|row| row.declaration == n(name))
            .unwrap()
            .keys
            .clone()
    };
    let c = |name: &str, arity: u32| DiscrTreeKey::Const(n(name), arity);
    use DiscrTreeKey::{Arrow, Other, Star};
    assert_eq!(
        keys("instDecidableAnd"),
        [c("Decidable", 1), c("And", 2), Star, Star]
    );
    assert_eq!(keys("instOfNatNat"), [c("OfNat", 2), c("Nat", 0), Star]);
    assert_eq!(keys("instBEqOfDecidableEq"), [c("BEq", 1), Star]);
    assert_eq!(
        keys("Nat.decLt"),
        [
            c("Decidable", 1),
            c("LT.lt", 4),
            c("Nat", 0),
            Star,
            Star,
            Star
        ]
    );
    assert_eq!(
        keys("instDecidableEqNat"),
        [c("Decidable", 1), c("Eq", 3), c("Nat", 0), Star, Star]
    );
    assert_eq!(keys("instLTNat"), [c("LT", 1), c("Nat", 0)]);
    assert_eq!(keys("instHAdd"), [c("HAdd", 3), Star, Star, Star]);
    assert_eq!(
        keys("instDecidableNot"),
        [c("Decidable", 1), c("Not", 1), Star]
    );
    assert_eq!(keys("Pi.instNonempty"), [c("Nonempty", 1), Arrow, Star]);
    assert_eq!(keys("instInhabitedSort"), [c("Inhabited", 1), Other]);
    let mut kinds = [0usize; 7];
    for row in &decoded.instances {
        assert!(
            matches!(row.keys[0], DiscrTreeKey::Const(..)),
            "{:?}",
            row.declaration
        );
        for key in &row.keys {
            kinds[match key {
                Star => 0,
                Other => 1,
                DiscrTreeKey::Lit(_) => 2,
                DiscrTreeKey::FVar(..) => 3,
                DiscrTreeKey::Const(..) => 4,
                Arrow => 5,
                DiscrTreeKey::Proj(..) => 6,
            }] += 1;
        }
    }
    assert_eq!(kinds, [239, 1, 0, 0, 289, 5, 0]);
    let simp_keys: usize = decoded
        .simps
        .iter()
        .chain(&decoded.method_specs_simps)
        .map(|entry| match &entry.kind {
            SimpKind::Theorem(theorem) => theorem.keys.len(),
            _ => 0,
        })
        .sum();
    let symm_keys: usize = decoded.symms.iter().map(|entry| entry.keys.len()).sum();
    // The same max_keys allowance covers named simp paths and each retained
    // grind symbol, in addition to instance/default-simp/symmetry paths.
    let grind_symbols: usize = decoded
        .grind_patterns
        .iter()
        .flatten()
        .map(|entry| entry.symbols.len())
        .sum();
    let total: usize = kinds.iter().sum::<usize>() + simp_keys + symm_keys + grind_symbols;
    let limits = |max_keys| DecodeLimits {
        max_keys,
        ..Default::default()
    };
    decode(blocks(), limits(total)).expect("the exact aggregate key budget must suffice");
    assert!(matches!(
        decode(blocks(), limits(total - 1)),
        Err(DecodeError::Limit { .. })
    ));
}

/// An instance entry whose stored path is `keys`, around a real Prelude entry.
fn with_keys(keys: Vec<Obj>) -> Vec<OpaqueExtensionBlock> {
    let original = entry("Lean.Meta.instanceExtension").ctor_child(0);
    let mut fields: Vec<Obj> = (0..5).map(|i| original.ctor_child(i)).collect();
    fields[0] = Obj::mk_array(keys);
    let wrapped = Obj::mk_ctor(0, vec![Obj::mk_ctor(0, fields, &[0])], &[]);
    one("Lean.Meta.instanceExtension", &wrapped)
}

#[test]
fn every_key_kind_decodes_and_forged_keys_refuse() {
    let name = |text: &str| inject_name(&n(text));
    let literal =
        |tag: u8, payload: Obj| Obj::mk_ctor(2, vec![Obj::mk_ctor(tag, vec![payload], &[])], &[]);
    let kinds = vec![
        Obj::mk_ctor(4, vec![name("Decidable"), Obj::mk_nat(1)], &[]),
        literal(0, Obj::mk_nat(5)),
        literal(0, Obj::mk_mpz(&[0, 1], false)),
        literal(1, Obj::mk_string("é")),
        Obj::mk_ctor(
            6,
            vec![name("Subtype"), Obj::mk_nat(0), Obj::mk_nat(0)],
            &[],
        ),
        Obj::mk_ctor(3, vec![name("h"), Obj::mk_nat(2)], &[]),
        Obj::mk_nat(0),
        Obj::mk_nat(1),
        Obj::mk_nat(5),
    ];
    let decoded = read(&with_keys(kinds)).unwrap();
    assert_eq!(
        decoded.instances[0].keys,
        [
            DiscrTreeKey::Const(n("Decidable"), 1),
            DiscrTreeKey::Lit(Literal::Nat(NatLit::from_u64(5))),
            DiscrTreeKey::Lit(Literal::Nat(NatLit::from_limbs_le(vec![0, 1]))),
            DiscrTreeKey::Lit(Literal::Str("é".into())),
            DiscrTreeKey::Proj(n("Subtype"), 0, 0),
            DiscrTreeKey::FVar(n("h"), 2),
            DiscrTreeKey::Star,
            DiscrTreeKey::Other,
            DiscrTreeKey::Arrow,
        ]
    );
    // FrankenLean's own artifacts store no path; that instance is left unindexed.
    assert!(
        read(&with_keys(vec![])).unwrap().instances[0]
            .keys
            .is_empty()
    );
    let head = || Obj::mk_ctor(4, vec![name("Decidable"), Obj::mk_nat(1)], &[]);
    for (why, forged) in [
        ("`lit` as a scalar", vec![head(), Obj::mk_nat(2)]),
        ("an unknown scalar key", vec![head(), Obj::mk_nat(7)]),
        (
            "an unknown key constructor",
            vec![head(), Obj::mk_ctor(7, vec![name("x")], &[])],
        ),
        (
            "`const` without its arity",
            vec![Obj::mk_ctor(4, vec![name("Decidable")], &[])],
        ),
        (
            "`const` naming a string",
            vec![Obj::mk_ctor(
                4,
                vec![Obj::mk_string("x"), Obj::mk_nat(1)],
                &[],
            )],
        ),
        (
            "an arity that is not a Nat",
            vec![Obj::mk_ctor(
                4,
                vec![name("Decidable"), Obj::mk_string("1")],
                &[],
            )],
        ),
        (
            "an unknown literal",
            vec![head(), literal(2, Obj::mk_nat(5))],
        ),
        (
            "a negative literal",
            vec![head(), literal(0, Obj::mk_mpz(&[1], true))],
        ),
        (
            "`proj` without its argument count",
            vec![
                head(),
                Obj::mk_ctor(6, vec![name("S"), Obj::mk_nat(0)], &[]),
            ],
        ),
    ] {
        assert!(read(&with_keys(forged)).is_err(), "{why} must refuse");
    }
}

/// `@[pp_using_anonymous_constructor]` (vendored `src/Init/Prelude.lean`) tags `And`, `Subtype`
/// and `Fin` in the pinned Prelude, and nothing there is `@[pp_nodot]` or an
/// `@[app_unexpander]`.
#[test]
fn real_prelude_decodes_the_delaborator_tags() {
    let decoded = read(blocks()).unwrap();
    let mut tagged: Vec<String> = decoded
        .pp_anonymous_constructor
        .iter()
        .map(Name::to_display_string)
        .collect();
    tagged.sort();
    assert_eq!(tagged, ["And", "Fin", "Subtype"]);
    assert!(decoded.pp_nodot.is_empty());
    assert!(decoded.app_unexpanders.is_empty());
}

/// The pinned `Init.NotationExtra` registers its unexpanders globally, `(a, b)` for
/// `Prod.mk` among them (vendored `src/Init/NotationExtra.lean`).
#[test]
fn real_notation_extra_decodes_its_app_unexpanders() {
    let lib = match std::env::var("FLN_REFERENCE_LIB") {
        Ok(dir) => std::path::PathBuf::from(dir),
        Err(_) => match std::env::var("HOME") {
            Ok(home) => std::path::PathBuf::from(home)
                .join(".elan/toolchains/leanprover--lean4---v4.36.0/lib/lean"),
            Err(_) => return,
        },
    };
    let path = lib.join("Init/NotationExtra.olean");
    let Ok(public) = std::fs::read(&path) else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "the pinned Reference library is required"
        );
        eprintln!("SKIP: pinned Reference lib/lean absent");
        return;
    };
    let server = std::fs::read(path.with_extension("olean.server")).unwrap();
    let private = std::fs::read(path.with_extension("olean.private")).unwrap();
    let blocks = OleanView::parse_with_dependencies(&private, &[&public, &server])
        .unwrap()
        .extension_payloads(WalkBudget::default(), 32 << 20)
        .unwrap();
    let decoded = read(&blocks).unwrap();
    let keys: std::collections::BTreeSet<String> = decoded
        .app_unexpanders
        .iter()
        .map(|entry| entry.key.to_display_string())
        .collect();
    for key in ["Prod.mk", "List.cons", "Unit.unit"] {
        assert!(keys.contains(key), "{key}: {keys:?}");
    }
    assert!(
        decoded
            .app_unexpanders
            .iter()
            .all(|entry| entry.scope.is_none())
    );
    let prod = decoded
        .app_unexpanders
        .iter()
        .find(|entry| entry.key == n("Prod.mk"))
        .unwrap();
    assert_eq!(prod.declaration, n("unexpandProdMk"));
}

/// The pinned `Init.Core` deprecates `Subtype.eq` and `PUnit.subsingleton` in favour of a new
/// name, and the in-kernel reduction constants with a message (vendored `src/Init/Core.lean`):
/// each is one `deprecatedAttr` entry, `(declaration, DeprecationEntry)`.
#[test]
fn real_core_decodes_its_deprecations() {
    let lib = match std::env::var("FLN_REFERENCE_LIB") {
        Ok(dir) => std::path::PathBuf::from(dir),
        Err(_) => match std::env::var("HOME") {
            Ok(home) => std::path::PathBuf::from(home)
                .join(".elan/toolchains/leanprover--lean4---v4.36.0/lib/lean"),
            Err(_) => return,
        },
    };
    let path = lib.join("Init/Core.olean");
    let Ok(public) = std::fs::read(&path) else {
        assert!(
            std::env::var_os("FLN_REQUIRE_REFERENCE").is_none(),
            "the pinned Reference library is required"
        );
        eprintln!("SKIP: pinned Reference lib/lean absent");
        return;
    };
    let server = std::fs::read(path.with_extension("olean.server")).unwrap();
    let private = std::fs::read(path.with_extension("olean.private")).unwrap();
    let blocks = OleanView::parse_with_dependencies(&private, &[&public, &server])
        .unwrap()
        .extension_payloads(WalkBudget::default(), 32 << 20)
        .unwrap();
    let decoded = read(&blocks).unwrap();
    let find = |declaration: &str| {
        decoded
            .deprecations
            .iter()
            .find(|entry| entry.declaration == n(declaration))
            .unwrap_or_else(|| panic!("{declaration}: {:?}", decoded.deprecations))
    };
    let renamed = find("Subtype.eq");
    assert_eq!(renamed.new_name, Some(n("Subtype.ext")));
    assert_eq!(renamed.text, None);
    assert_eq!(renamed.since.as_deref(), Some("2025-10-26"));
    assert_eq!(find("PUnit.subsingleton").new_name, Some(n("PUnit.ext")));
    for (old, replacement) in [
        ("if_pos", "ite_eq_left"),
        ("if_neg", "ite_eq_right"),
        ("dif_pos", "dite_eq_left"),
        ("dif_neg", "dite_eq_right"),
    ] {
        let entry = find(old);
        assert_eq!(entry.new_name, Some(n(replacement)), "{old}");
        assert_eq!(entry.text, None, "{old}");
        assert_eq!(entry.since.as_deref(), Some("2026-07-21"), "{old}");
    }
}

/// A deprecation entry is `(Name, DeprecationEntry)` with three `Option` fields; a declaration
/// deprecated twice, a non-`Option` field and a non-`String` text are refused.
#[test]
fn deprecation_entries_decode_their_options_and_forgeries_refuse() {
    let extension = "Lean.Linter.deprecatedAttr";
    let some = |value: Obj| Obj::mk_ctor(1, vec![value], &[]);
    let none = || Obj::mk_nat(0);
    let pair = |declaration: &str, fields: Vec<Obj>| {
        Obj::mk_ctor(
            0,
            vec![inject_name(&n(declaration)), Obj::mk_ctor(0, fields, &[])],
            &[],
        )
    };
    let entry = pair(
        "Old.f",
        vec![
            some(inject_name(&n("New.f"))),
            none(),
            some(Obj::mk_string("2025-01-01")),
        ],
    );
    let single = one(extension, &entry);
    let decoded = read(&single).unwrap();
    assert_eq!(decoded.deprecations.len(), 1);
    let row = &decoded.deprecations[0];
    assert_eq!(row.declaration, n("Old.f"));
    assert_eq!(row.new_name, Some(n("New.f")));
    assert_eq!(row.text, None);
    assert_eq!(row.since.as_deref(), Some("2025-01-01"));
    let mut repeated = single.clone();
    repeated[0].entries.push(single[0].entries[0].clone());
    assert!(matches!(read(&repeated), Err(DecodeError::Shape { .. })));
    for (index, forged) in [
        pair("Old.g", vec![none(), none()]),
        pair("Old.g", vec![Obj::mk_nat(2), none(), none()]),
        pair("Old.g", vec![none(), some(inject_name(&n("text"))), none()]),
        pair("Old.g", vec![some(Obj::mk_string("New.g")), none(), none()]),
    ]
    .into_iter()
    .enumerate()
    {
        assert!(read(&one(extension, &forged)).is_err(), "forgery {index}");
    }
}

#[test]
fn real_prelude_symmetry_paths_are_decoded_and_reemitted_without_recomputation() {
    use fln_olean::source_extensions::SYMM_EXTENSION;
    use fln_olean::write::source::{SourceMetadata, encode_module_with_source_metadata};
    use fln_olean::write::{ModuleWriteInput, OleanWriteHeader, WriteBudget};
    let decoded = read(blocks()).unwrap();
    assert!(!decoded.uninterpreted.contains(&n(SYMM_EXTENSION)));
    assert_eq!(decoded.symms.len(), 1);
    assert_eq!(decoded.symms[0].declaration, n("Eq.symm"));
    assert_eq!(
        decoded.symms[0].keys,
        [DiscrTreeKey::Const(n("Eq"), 1), DiscrTreeKey::Star]
    );
    assert_eq!(decoded.symms[0].scope, None);
    for version in fln_olean::format::OLEAN_ACCEPTED_VERSIONS {
        let encoded = encode_module_with_source_metadata(
            ModuleWriteInput {
                is_module: false,
                imports: &[],
                constants: &[],
                extra_const_names: &[],
            },
            &SourceMetadata {
                symms: decoded.symms.clone(),
                ..SourceMetadata::default()
            },
            OleanWriteHeader {
                version: *version,
                flags: 1,
                lean_version: fln_olean::format::PIN_TAG.strip_prefix('v').unwrap(),
                githash: fln_olean::format::PIN_COMMIT,
                base_addr: 2 * fln_olean::format::REGION_ALIGN as u64,
            },
            WriteBudget::default(),
        )
        .unwrap();
        let actual = OleanView::parse(&encoded.bytes)
            .unwrap()
            .extension_payloads(WalkBudget::default(), 4 << 20)
            .unwrap();
        assert_eq!(read(&actual).unwrap().symms, decoded.symms);
    }
}

#[test]
fn symmetry_decode_preserves_repeats_and_refuses_forged_scope_or_payload_shapes() {
    use fln_olean::source_extensions::{Decoder, SYMM_EXTENSION};
    let original = entry(SYMM_EXTENSION);
    let valid = one(SYMM_EXTENSION, &original);
    let mut repeated = valid.clone();
    let duplicate = repeated[0].entries[0].clone();
    repeated[0].entries.push(duplicate);
    let rows = read(&repeated).unwrap().symms;
    assert_eq!(rows.len(), 2);
    assert_eq!(rows[0], rows[1]);
    let core = original.ctor_child(0);
    for malformed in [
        Obj::mk_nat(0),
        Obj::mk_ctor(2, vec![core.clone_ref()], &[]),
        Obj::mk_ctor(1, vec![core.clone_ref()], &[]),
        Obj::mk_ctor(
            1,
            vec![inject_name(&Name::anonymous()), core.clone_ref()],
            &[],
        ),
        Obj::mk_ctor(
            0,
            vec![Obj::mk_ctor(
                0,
                vec![inject_name(&Name::anonymous()), core.ctor_child(1)],
                &[],
            )],
            &[],
        ),
        Obj::mk_ctor(
            0,
            vec![Obj::mk_ctor(
                0,
                vec![core.ctor_child(0), Obj::mk_nat(7)],
                &[],
            )],
            &[],
        ),
    ] {
        assert!(
            !read(&one(SYMM_EXTENSION, &malformed))
                .unwrap_err()
                .is_resource()
        );
    }
    let mut decoder = Decoder::new(DecodeLimits {
        max_keys: rows[0].keys.len(),
        ..DecodeLimits::default()
    });
    assert_eq!(decoder.decode(&valid).unwrap().symms.len(), 1);
    assert!(decoder.decode(&valid).unwrap_err().is_resource());
    assert!(decoder.decode(&[]).unwrap_err().is_resource());
}

#[test]
fn ext_decode_preserves_priorities_repeats_and_refuses_forged_shapes() {
    use fln_olean::source_extensions::{Decoder, EXT_EXTENSION, ExtEntry};
    use fln_olean::write::source::{SourceMetadata, encode_module_with_source_metadata};
    use fln_olean::write::{ModuleWriteInput, OleanWriteHeader, WriteBudget};
    let rows = vec![
        ExtEntry {
            declaration: n("StateT.ext"),
            priority: 1000,
            keys: vec![
                DiscrTreeKey::Const(n("StateT"), 3),
                DiscrTreeKey::Star,
                DiscrTreeKey::Star,
                DiscrTreeKey::Star,
            ],
            scope: None,
        },
        ExtEntry {
            declaration: n("Custom.ext"),
            priority: 2500,
            keys: vec![DiscrTreeKey::Arrow, DiscrTreeKey::Star],
            scope: Some(n("ExtScope")),
        },
    ];
    let encoded = encode_module_with_source_metadata(
        ModuleWriteInput {
            is_module: false,
            imports: &[],
            constants: &[],
            extra_const_names: &[],
        },
        &SourceMetadata {
            exts: vec![rows[0].clone(), rows[1].clone(), rows[0].clone()],
            ..SourceMetadata::default()
        },
        OleanWriteHeader {
            version: 2,
            flags: 1,
            lean_version: fln_olean::format::PIN_TAG.strip_prefix('v').unwrap(),
            githash: fln_olean::format::PIN_COMMIT,
            base_addr: 2 * fln_olean::format::REGION_ALIGN as u64,
        },
        WriteBudget::default(),
    )
    .unwrap();
    let captured = OleanView::parse(&encoded.bytes)
        .unwrap()
        .extension_payloads(WalkBudget::default(), 4 << 20)
        .unwrap();
    let decoded = read(&captured).unwrap();
    assert!(!decoded.uninterpreted.contains(&n(EXT_EXTENSION)));
    assert_eq!(decoded.exts.len(), 3);
    assert_eq!(decoded.exts[0], rows[0]);
    assert_eq!(decoded.exts[1], rows[1]);
    assert_eq!(decoded.exts[2], rows[0]);

    let valid_entry = materialize(
        &captured
            .iter()
            .find(|block| block.name == n(EXT_EXTENSION))
            .unwrap()
            .entries[0],
        0,
    )
    .unwrap();
    let core = valid_entry.ctor_child(0);
    for malformed in [
        Obj::mk_nat(0),
        Obj::mk_ctor(2, vec![core.clone_ref()], &[]),
        Obj::mk_ctor(1, vec![core.clone_ref()], &[]),
        Obj::mk_ctor(
            1,
            vec![inject_name(&Name::anonymous()), core.clone_ref()],
            &[],
        ),
        Obj::mk_ctor(
            0,
            vec![Obj::mk_ctor(
                0,
                vec![
                    inject_name(&Name::anonymous()),
                    core.ctor_child(1),
                    core.ctor_child(2),
                ],
                &[],
            )],
            &[],
        ),
        Obj::mk_ctor(
            0,
            vec![Obj::mk_ctor(
                0,
                vec![core.ctor_child(0), core.ctor_child(1), Obj::mk_nat(7)],
                &[],
            )],
            &[],
        ),
        Obj::mk_ctor(
            0,
            vec![Obj::mk_ctor(
                0,
                vec![core.ctor_child(0), core.ctor_child(1)],
                &[],
            )],
            &[],
        ),
    ] {
        assert!(
            !read(&one(EXT_EXTENSION, &malformed))
                .unwrap_err()
                .is_resource()
        );
    }

    let single = one(EXT_EXTENSION, &valid_entry);
    let mut decoder = Decoder::new(DecodeLimits {
        max_keys: rows[0].keys.len(),
        ..DecodeLimits::default()
    });
    assert_eq!(decoder.decode(&single).unwrap().exts.len(), 1);
    assert!(decoder.decode(&single).unwrap_err().is_resource());
    assert!(decoder.decode(&[]).unwrap_err().is_resource());
}

#[test]
fn real_prelude_custom_eliminators_decode_and_reemit_without_recomputation() {
    use fln_olean::source_extensions::{CUSTOM_ELIMINATOR_EXTENSION, CustomEliminatorEntry};
    use fln_olean::write::source::{SourceMetadata, encode_module_with_source_metadata};
    use fln_olean::write::{ModuleWriteInput, OleanWriteHeader, WriteBudget};
    let decoded = read(blocks()).unwrap();
    assert!(
        !decoded
            .uninterpreted
            .contains(&n(CUSTOM_ELIMINATOR_EXTENSION))
    );
    assert_eq!(
        decoded.custom_eliminators,
        vec![
            CustomEliminatorEntry {
                induction: false,
                type_names: vec![n("Decidable")],
                elim_name: n("Decidable.falseTrueCases"),
                scope: None,
            },
            CustomEliminatorEntry {
                induction: true,
                type_names: vec![n("Decidable")],
                elim_name: n("Decidable.falseTrueCases"),
                scope: None,
            },
        ]
    );
    for version in fln_olean::format::OLEAN_ACCEPTED_VERSIONS {
        let encoded = encode_module_with_source_metadata(
            ModuleWriteInput {
                is_module: false,
                imports: &[],
                constants: &[],
                extra_const_names: &[],
            },
            &SourceMetadata {
                custom_eliminators: decoded.custom_eliminators.clone(),
                ..SourceMetadata::default()
            },
            OleanWriteHeader {
                version: *version,
                flags: 1,
                lean_version: fln_olean::format::PIN_TAG.strip_prefix('v').unwrap(),
                githash: fln_olean::format::PIN_COMMIT,
                base_addr: 2 * fln_olean::format::REGION_ALIGN as u64,
            },
            WriteBudget::default(),
        )
        .unwrap();
        let actual = OleanView::parse(&encoded.bytes)
            .unwrap()
            .extension_payloads(WalkBudget::default(), 4 << 20)
            .unwrap();
        assert_eq!(
            read(&actual).unwrap().custom_eliminators,
            decoded.custom_eliminators
        );
    }
}

#[test]
fn custom_eliminators_decode_refuses_forged_scope_or_payload_shapes() {
    use fln_olean::source_extensions::{CUSTOM_ELIMINATOR_EXTENSION, Decoder};
    let original = entry(CUSTOM_ELIMINATOR_EXTENSION);
    let valid = one(CUSTOM_ELIMINATOR_EXTENSION, &original);
    let core = original.ctor_child(0);
    let type_names = core.ctor_child(0);
    let elim_name = core.ctor_child(1);
    let empty_array = Obj::mk_array(vec![]);
    let anon_array = Obj::mk_array(vec![inject_name(&Name::anonymous())]);
    for malformed in [
        Obj::mk_nat(0),
        Obj::mk_ctor(2, vec![core.clone_ref()], &[]),
        Obj::mk_ctor(1, vec![core.clone_ref()], &[]),
        Obj::mk_ctor(
            1,
            vec![inject_name(&Name::anonymous()), core.clone_ref()],
            &[],
        ),
        // Invalid bool scalar value (2).
        Obj::mk_ctor(
            0,
            vec![Obj::mk_ctor(
                0,
                vec![type_names.clone_ref(), elim_name.clone_ref()],
                &[2],
            )],
            &[],
        ),
        // Missing scalar byte.
        Obj::mk_ctor(
            0,
            vec![Obj::mk_ctor(
                0,
                vec![type_names.clone_ref(), elim_name.clone_ref()],
                &[],
            )],
            &[],
        ),
        // Empty typeNames array.
        Obj::mk_ctor(
            0,
            vec![Obj::mk_ctor(
                0,
                vec![empty_array, elim_name.clone_ref()],
                &[0],
            )],
            &[],
        ),
        // Anonymous type name.
        Obj::mk_ctor(
            0,
            vec![Obj::mk_ctor(
                0,
                vec![anon_array, elim_name.clone_ref()],
                &[0],
            )],
            &[],
        ),
        // Anonymous eliminator name.
        Obj::mk_ctor(
            0,
            vec![Obj::mk_ctor(
                0,
                vec![type_names.clone_ref(), inject_name(&Name::anonymous())],
                &[0],
            )],
            &[],
        ),
    ] {
        assert!(
            !read(&one(CUSTOM_ELIMINATOR_EXTENSION, &malformed))
                .unwrap_err()
                .is_resource()
        );
    }
    let mut decoder = Decoder::new(DecodeLimits {
        max_indices: 1,
        ..DecodeLimits::default()
    });
    assert_eq!(decoder.decode(&valid).unwrap().custom_eliminators.len(), 1);
    assert!(decoder.decode(&valid).unwrap_err().is_resource());
}

#[test]
fn actual_prelude_constructor_eliminator_tags_roundtrip_independently() {
    use fln_olean::source_extensions::{ELAB_AS_ELIM_EXTENSION, sparse_cases_on_extension_name};
    use fln_olean::write::source::{SourceMetadata, encode_module_with_source_metadata};
    use fln_olean::write::{ModuleWriteInput, OleanWriteHeader, WriteBudget};
    let decoded = read(blocks()).unwrap();
    assert!(!decoded.uninterpreted.contains(&n(ELAB_AS_ELIM_EXTENSION)));
    assert!(
        !decoded
            .uninterpreted
            .contains(&sparse_cases_on_extension_name())
    );
    for declaration in [
        "Bool.false.elim",
        "Bool.true.elim",
        "Nat.zero.elim",
        "Nat.succ.elim",
    ] {
        assert!(
            decoded.elab_as_elim.contains(&n(declaration)),
            "{declaration}"
        );
        assert!(
            decoded.sparse_cases_on.contains(&n(declaration)),
            "{declaration}"
        );
    }
    for declaration in ["Bool.ctorElim", "Nat.rec", "Eq.symm"] {
        assert!(
            !decoded.elab_as_elim.contains(&n(declaration)),
            "{declaration}"
        );
        assert!(
            !decoded.sparse_cases_on.contains(&n(declaration)),
            "{declaration}"
        );
    }
    for names in [&decoded.elab_as_elim, &decoded.sparse_cases_on] {
        assert!(names.windows(2).all(|pair| pair[0].quick_lt(&pair[1])));
    }
    let mut elab = decoded.elab_as_elim.clone();
    elab.reverse();
    let mut sparse = decoded.sparse_cases_on.clone();
    sparse.reverse();
    for version in fln_olean::format::OLEAN_ACCEPTED_VERSIONS {
        let encoded = encode_module_with_source_metadata(
            ModuleWriteInput {
                is_module: false,
                imports: &[],
                constants: &[],
                extra_const_names: &[],
            },
            &SourceMetadata {
                elab_as_elim: elab.clone(),
                sparse_cases_on: sparse.clone(),
                ..SourceMetadata::default()
            },
            OleanWriteHeader {
                version: *version,
                flags: 1,
                lean_version: fln_olean::format::PIN_TAG.strip_prefix('v').unwrap(),
                githash: fln_olean::format::PIN_COMMIT,
                base_addr: 2 * fln_olean::format::REGION_ALIGN as u64,
            },
            WriteBudget::default(),
        )
        .unwrap();
        let blocks = OleanView::parse(&encoded.bytes)
            .unwrap()
            .extension_payloads(WalkBudget::default(), 4 << 20)
            .unwrap();
        let actual = read(&blocks).unwrap();
        assert_eq!(actual.elab_as_elim, decoded.elab_as_elim);
        assert_eq!(actual.sparse_cases_on, decoded.sparse_cases_on);
        assert!(actual.aux_recursors.is_empty());
    }
}

#[test]
fn eliminator_tags_refuse_bad_names_duplicates_and_private_identity_lookalikes() {
    use fln_olean::source_extensions::{ELAB_AS_ELIM_EXTENSION, sparse_cases_on_extension_name};
    for extension in [n(ELAB_AS_ELIM_EXTENSION), sparse_cases_on_extension_name()] {
        let one = |object: &Obj| {
            vec![OpaqueExtensionBlock {
                name: extension.clone(),
                entries: vec![compact(object, 0).unwrap()],
            }]
        };
        let valid = one(&inject_name(&n("Payload.left.elim")));
        assert!(read(&valid).is_ok());
        for malformed in [
            inject_name(&Name::anonymous()),
            Obj::mk_nat(7),
            Obj::mk_string("Payload.left.elim"),
        ] {
            assert!(!read(&one(&malformed)).unwrap_err().is_resource());
        }
        let mut repeated = valid;
        let duplicate = repeated[0].entries[0].clone();
        repeated[0].entries.push(duplicate);
        assert!(!read(&repeated).unwrap_err().is_resource());
    }
    let numeric = sparse_cases_on_extension_name();
    let string_zero = n(&numeric.to_display_string());
    assert_ne!(numeric, string_zero);
    let lookalike = [OpaqueExtensionBlock {
        name: string_zero.clone(),
        entries: vec![compact(&inject_name(&n("Payload.left.elim")), 0).unwrap()],
    }];
    let decoded = read(&lookalike).unwrap();
    assert!(decoded.sparse_cases_on.is_empty());
    assert_eq!(decoded.uninterpreted, [string_zero]);
}

#[test]
fn matcher_info_extension_decodes_prelude_and_refuses_malformed_or_duplicate_rows() {
    use fln_olean::source_extensions::{MATCHER_INFO_EXTENSION, MatcherAltParamInfo};
    let decoded = read(blocks()).unwrap();
    assert!(!decoded.uninterpreted.contains(&n(MATCHER_INFO_EXTENSION)));
    assert!(
        !decoded.matcher_infos.is_empty(),
        "prelude.olean must contain Lean.Meta.Match.Extension.extension entries"
    );
    let get_d = decoded
        .matcher_infos
        .iter()
        .find(|row| row.matcher == n("Option.getD.match_1"))
        .or_else(|| decoded.matcher_infos.first())
        .unwrap();
    assert!(get_d.num_discrs > 0);
    assert!(!get_d.alt_infos.is_empty());
    assert_eq!(get_d.discr_h_names.len(), get_d.num_discrs as usize);
    if get_d.matcher == n("Option.getD.match_1") {
        assert_eq!(get_d.num_params, 1);
        assert_eq!(get_d.num_discrs, 1);
        assert_eq!(get_d.u_elim_pos, Some(1));
        assert_eq!(
            get_d.alt_infos,
            vec![
                MatcherAltParamInfo {
                    num_fields: 1,
                    num_overlaps: 0,
                    has_unit_thunk: false,
                },
                MatcherAltParamInfo {
                    num_fields: 0,
                    num_overlaps: 0,
                    has_unit_thunk: true,
                },
            ]
        );
    }
    // Duplicate entry must be refused as a shape error.
    let first_block = blocks()
        .iter()
        .find(|b| b.name == n(MATCHER_INFO_EXTENSION))
        .unwrap();
    let dup = vec![OpaqueExtensionBlock {
        name: n(MATCHER_INFO_EXTENSION),
        entries: vec![
            first_block.entries[0].clone(),
            first_block.entries[0].clone(),
        ],
    }];
    assert!(!read(&dup).unwrap_err().is_resource());
    // Non-constructor / wrong-shape payload must be refused.
    for bad in [Obj::mk_nat(0), inject_name(&n("Bad.match_1"))] {
        assert!(
            !read(&one(MATCHER_INFO_EXTENSION, &bad))
                .unwrap_err()
                .is_resource()
        );
    }
}
