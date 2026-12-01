//! The module graph and visibility flags must have one reading across the chain.
#![forbid(unsafe_code)]

use super::*;
use fln_olean::format::{OLEAN_ACCEPTED_VERSIONS, PIN_COMMIT, PIN_TAG, REGION_ALIGN};
use fln_olean::region::ModuleImport;
use fln_olean::write::{ModuleWriteInput, OleanWriteHeader, WriteBudget, encode_module};

pub(super) fn encode(region: u64, is_module: bool, imports: &[ModuleImport]) -> Vec<u8> {
    encode_module(
        ModuleWriteInput {
            is_module,
            imports,
            constants: &[],
            extra_const_names: &[],
        },
        OleanWriteHeader {
            version: OLEAN_ACCEPTED_VERSIONS[0],
            flags: 1,
            lean_version: PIN_TAG.trim_start_matches('v'),
            githash: PIN_COMMIT,
            base_addr: region * REGION_ALIGN as u64,
        },
        WriteBudget::default(),
    )
    .unwrap()
    .bytes
}

fn import(module: Name) -> ModuleImport {
    ModuleImport {
        module,
        import_all: false,
        is_exported: true,
        is_meta: false,
    }
}

#[test]
fn independent_header_agreement_checks_structure_order_multiplicity_and_flags() {
    let prefix = Name::from_components(["A"]);
    let number = import(Name::num(prefix.clone(), 7));
    let text = import(Name::str(prefix.clone(), "7"));
    let dotted = import(Name::str(Name::anonymous(), "A.7"));
    let imports = [number.clone(), text.clone(), number.clone(), dotted.clone()];
    let bytes = encode(2, false, &imports);
    let limits = OleanDecodeLimits::new(bytes.len());
    let decoded = decode_olean_artifact(&bytes, limits).unwrap();
    assert!(matches!(decoded.independent, IndependentReading::Read(_)));
    let mut changed = decoded.module.clone();
    changed.is_module = true;
    let mismatch = |primary: &OleanModuleData| {
        assert!(matches!(
            checker_reading(&[&bytes], primary, limits, CheckerReading::Read),
            Err(OleanDecodeError::ModuleImportsMismatch { part: None })
        ))
    };
    mismatch(&changed);
    let mut variants = vec![
        vec![number.clone(), text.clone(), dotted.clone()],
        vec![text, number.clone(), number, dotted],
        vec![],
    ];
    for field in 0..5 {
        let mut rows = imports.to_vec();
        let row = &mut rows[0];
        match field {
            0 => row.import_all = true,
            1 => row.is_exported = false,
            2 => row.is_meta = true,
            3 => row.module = Name::str(Name::anonymous(), "A.7"),
            _ => row.module = Name::num_overflowing(prefix.clone(), 7),
        }
        variants.push(rows);
    }
    for rows in variants {
        changed = decoded.module.clone();
        changed.imports = rows;
        mismatch(&changed);
    }
    let unread = checker_reading(&[&[]], &decoded.module, limits, CheckerReading::Read).unwrap();
    assert!(matches!(unread, IndependentReading::Unread(_)));
    let skipped = checker_reading(&[&bytes], &changed, limits, CheckerReading::Skip).unwrap();
    assert!(matches!(skipped, IndependentReading::Unread(_)));
}

#[test]
fn companion_kind_and_import_disagreements_refuse_the_complete_module() {
    let row = import(Name::from_components(["Dep"]));
    let imports = [row.clone(), row];
    let public = encode(2, true, &imports);
    let server = encode(4, true, &imports);
    let private = encode(6, true, &imports);
    let limits = OleanDecodeLimits::new(1024 * 1024);
    let result = decode_olean_module_artifacts(&public, &server, &private, limits).unwrap();
    assert_eq!(result.module.imports, imports);
    let mut changed = imports.clone();
    changed[1].is_meta = true;
    for (kind, imports) in [
        (false, imports.as_slice()),
        (true, changed.as_slice()),
        (true, &imports[..1]),
    ] {
        for part in [OleanCompanionPart::Server, OleanCompanionPart::Private] {
            let bytes = encode(
                if part == OleanCompanionPart::Server {
                    4
                } else {
                    6
                },
                kind,
                imports,
            );
            let (s, p) = if part == OleanCompanionPart::Server {
                (&bytes, &private)
            } else {
                (&server, &bytes)
            };
            let result = decode_olean_module_artifacts(&public, s, p, limits);
            assert!(matches!(
                result,
                Err(OleanDecodeError::ModuleImportsMismatch { part: Some(observed) })
                    if observed == part
            ));
        }
    }
}

#[test]
fn decoder_disagreement_and_inconsistent_input_have_distinct_verdicts() {
    use OleanDecodeError::ModuleImportsMismatch;
    assert_eq!(
        ModuleImportsMismatch { part: None }.disposition(),
        ("inconclusive", 3)
    );
    for part in [OleanCompanionPart::Server, OleanCompanionPart::Private] {
        assert_eq!(
            ModuleImportsMismatch { part: Some(part) }.disposition(),
            ("decode", 1)
        );
    }
}

#[test]
fn frontier_does_not_refuse_a_module_on_decoder_disagreement() {
    let module = Name::from_components(["Header"]);
    let mismatch = OleanCheckError::IndependentReadingDiffers {
        name: module.clone(),
        detail: "declaration inventory differs".to_owned(),
    };
    assert!(matches!(
        frontier_error_verdict(mismatch),
        OleanModuleVerdict::Inconclusive(_)
    ));
    for part in [None, Some(OleanCompanionPart::Private)] {
        let error = OleanDecodeError::ModuleImportsMismatch { part };
        for failure in [
            OleanCheckError::Decode(error.clone()),
            OleanCheckError::ModuleDecode {
                module: module.clone(),
                error: error.clone(),
            },
        ] {
            let verdict = frontier_error_verdict(failure);
            if part.is_none() {
                assert!(matches!(verdict, OleanModuleVerdict::Inconclusive(_)));
            } else {
                assert!(matches!(verdict, OleanModuleVerdict::Failed(_)));
            }
        }
    }
}
