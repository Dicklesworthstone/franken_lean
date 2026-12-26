//! Wire and budget tests; these rows describe declarations and admit none.
use super::*;
use crate::region::{OleanView, OpaqueExtensionBlock, WalkBudget};
use crate::source_extensions::{self, DecodeError, DecodeLimits, SourceExtensions};
use fln_rt::convert::inject_name;
use fln_rt::region::compact;

fn n(text: &str) -> Name {
    Name::from_components(text.split('.'))
}

fn row(declaration: &str, axioms: &[&str]) -> ExportedAxiomsEntry {
    ExportedAxiomsEntry {
        declaration: n(declaration),
        axioms: axioms.iter().map(|axiom| n(axiom)).collect(),
    }
}

fn encode(rows: Vec<ExportedAxiomsEntry>) -> WResult<Vec<OpaqueExtensionBlock>> {
    let encoded = encode_module_with_source_metadata(
        ModuleWriteInput {
            is_module: true,
            imports: &[],
            constants: &[],
            extra_const_names: &[],
        },
        &SourceMetadata {
            exported_axioms: rows,
            ..SourceMetadata::default()
        },
        OleanWriteHeader {
            version: 3,
            flags: 1,
            lean_version: crate::format::PIN_TAG.strip_prefix('v').unwrap(),
            githash: crate::format::PIN_COMMIT,
            base_addr: 2 * crate::format::REGION_ALIGN as u64,
        },
        WriteBudget::default(),
    )?;
    Ok(OleanView::parse(&encoded.bytes)
        .unwrap()
        .extension_payloads(WalkBudget::default(), 1 << 20)
        .unwrap())
}

fn decode(entries: Vec<Vec<u8>>, limits: DecodeLimits) -> Result<SourceExtensions, DecodeError> {
    let name = exported_axioms_extension_name();
    source_extensions::decode(&[OpaqueExtensionBlock { name, entries }], limits)
}

/// A pair as the pin writes it, with anything in the second place.
fn wire(declaration: &Name, second: Obj) -> Vec<u8> {
    let mut fields = (0..layout::PROD_POINTERS)
        .map(|_| Obj::mk_nat(0))
        .collect::<Vec<_>>();
    fields[layout::PROD_FST] = inject_name(declaration);
    fields[layout::PROD_SND] = second;
    compact(&Obj::mk_ctor(0, fields, &[]), 0).unwrap()
}

#[test]
fn the_table_is_read_as_it_was_written_in_quick_order() {
    let rows = vec![
        row("T.proved", &["Classical.choice", "Quot.sound", "propext"]),
        row("T.free", &[]),
        row("T.assumed", &["T.assumed"]),
        row("T.other", &["propext"]),
    ];
    let mut expected = rows.clone();
    expected.sort_by(|left, right| left.declaration.quick_cmp(&right.declaration));
    let blocks = encode(rows).unwrap();
    let selected: Vec<_> = blocks
        .iter()
        .filter(|block| block.name == exported_axioms_extension_name())
        .collect();
    assert_eq!(selected.len(), 1);
    let decoded = source_extensions::decode(&blocks, DecodeLimits::default()).unwrap();
    assert_eq!(decoded.exported_axioms, expected);
    assert!(decoded.uninterpreted.is_empty());

    // Each row counts, and so does each axiom of each row.
    let entries = selected[0].entries.clone();
    let limited = |max_entries| {
        let limits = DecodeLimits {
            max_entries,
            ..DecodeLimits::default()
        };
        decode(entries.clone(), limits)
    };
    assert_eq!(limited(4 + 5).unwrap(), decoded);
    assert!(matches!(
        limited(4 + 4),
        Err(DecodeError::Limit {
            resource: "exported axiom cells"
        })
    ));
}

#[test]
fn malformed_and_unsorted_tables_are_refused_as_a_whole() {
    let mut names = [n("First"), n("Second")];
    names.sort_by(Name::quick_cmp);
    let list = |axioms: &[Name]| Obj::mk_array(axioms.iter().map(inject_name).collect());
    let valid = wire(&names[0], list(&[n("propext")]));
    assert!(decode(vec![valid.clone()], DecodeLimits::default()).is_ok());
    for second in [
        wire(&names[1], Obj::mk_nat(0)),
        wire(&names[1], inject_name(&n("propext"))),
        wire(&names[1], list(&[Name::anonymous()])),
        wire(&Name::anonymous(), list(&[])),
        wire(&names[0], list(&[])),
    ] {
        assert!(matches!(
            decode(vec![valid.clone(), second], DecodeLimits::default()),
            Err(DecodeError::Shape { .. })
        ));
    }
    let later = wire(&names[1], list(&[]));
    assert!(decode(vec![valid.clone(), later.clone()], DecodeLimits::default()).is_ok());
    assert!(matches!(
        decode(vec![later, valid], DecodeLimits::default()),
        Err(DecodeError::Shape { .. })
    ));
    for rows in [
        vec![row("T", &[]), row("T", &["propext"])],
        vec![ExportedAxiomsEntry {
            declaration: Name::anonymous(),
            axioms: Vec::new(),
        }],
        vec![ExportedAxiomsEntry {
            declaration: n("T"),
            axioms: vec![Name::anonymous()],
        }],
    ] {
        assert!(matches!(encode(rows), Err(WriteError::Contract { .. })));
    }
}
