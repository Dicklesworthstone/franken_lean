use super::*;
use crate::region::{OleanView, WalkBudget};
use crate::source_extensions::{DecodeLimits, macros};

fn name(value: &str) -> Name {
    Name::from_components(value.split('.'))
}

fn rows() -> Vec<MacroEntry> {
    let first = MacroEntry {
        key: Name::str(Name::anonymous(), "term_a.b_"),
        declaration: Name::str(Name::num(name("_private.Provider"), 3), "expand"),
        scope: None,
    };
    vec![
        first.clone(),
        MacroEntry {
            key: first.key.clone(),
            declaration: name("Provider.scopedExpansion"),
            scope: Some(name("Activated")),
        },
        first,
    ]
}

fn encode(rows: Vec<MacroEntry>, version: u8, budget: WriteBudget) -> WResult<EncodedModule> {
    encode_module_with_source_metadata(
        ModuleWriteInput {
            is_module: false,
            imports: &[],
            constants: &[],
            extra_const_names: &[],
        },
        &SourceMetadata {
            macros: rows,
            ..Default::default()
        },
        OleanWriteHeader {
            version,
            flags: 1,
            lean_version: format::PIN_TAG.strip_prefix('v').unwrap(),
            githash: format::PIN_COMMIT,
            base_addr: 2 * format::REGION_ALIGN as u64,
        },
        budget,
    )
}

#[test]
fn macro_journal_preserves_scope_order_duplicates_and_structural_names() {
    for &version in format::OLEAN_ACCEPTED_VERSIONS {
        let encoded = encode(rows(), version, WriteBudget::default()).unwrap();
        let blocks = OleanView::parse(&encoded.bytes)
            .unwrap()
            .extension_payloads(WalkBudget::default(), 1 << 20)
            .unwrap();
        assert_eq!(blocks.len(), 1);
        assert_eq!(blocks[0].name, name(macros::MACRO_EXTENSION));
        assert_eq!(
            macros::decode(&blocks, DecodeLimits::default()).unwrap(),
            rows()
        );
        let exact = WriteBudget {
            max_bytes: encoded.report.file_bytes,
            max_objects: encoded.report.runtime_objects,
        };
        assert_eq!(encode(rows(), version, exact).unwrap().bytes, encoded.bytes);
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
                encode(rows(), version, budget),
                Err(WriteError::Budget { .. })
            ));
        }
    }
}

#[test]
fn anonymous_macro_names_refuse_the_complete_journal() {
    for invalid in [
        MacroEntry {
            key: Name::anonymous(),
            ..rows().remove(0)
        },
        MacroEntry {
            declaration: Name::anonymous(),
            ..rows().remove(0)
        },
        MacroEntry {
            scope: Some(Name::anonymous()),
            ..rows().remove(0)
        },
    ] {
        let mut input = rows();
        input.push(invalid);
        assert!(matches!(
            encode(input, 2, WriteBudget::default()),
            Err(WriteError::Contract { .. })
        ));
    }
}
