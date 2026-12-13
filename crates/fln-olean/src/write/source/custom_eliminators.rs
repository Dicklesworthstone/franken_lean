//! The pin's chronological global/scoped custom `cases`/`induction` eliminator registrations.
use super::*;

impl Encoder {
    pub(super) fn custom_eliminators_block(
        &mut self,
        rows: &[CustomEliminatorEntry],
    ) -> WResult<Obj> {
        self.source_array_bound(rows.len())?;
        let mut entries = Vec::with_capacity(rows.len());
        for row in rows {
            if row.elim_name.is_anonymous()
                || row.type_names.is_empty()
                || row.type_names.iter().any(Name::is_anonymous)
                || row.scope.as_ref().is_some_and(Name::is_anonymous)
            {
                return Err(WriteError::Contract {
                    what: "invalid custom-eliminator declaration, target type, or scope",
                });
            }
            self.source_array_bound(row.type_names.len())?;
            let mut type_names = Vec::with_capacity(row.type_names.len());
            for type_name in &row.type_names {
                type_names.push(self.name(type_name)?);
            }
            let type_names = self.array(type_names)?;
            let elim_name = self.name(&row.elim_name)?;
            let entry = self.ctor(0, vec![type_names, elim_name], &[u8::from(row.induction)])?;
            entries.push(match &row.scope {
                None => self.ctor(layout::SCOPE_GLOBAL, vec![entry], &[])?,
                Some(scope) => {
                    let scope = self.name(scope)?;
                    self.ctor(layout::SCOPE_SCOPED, vec![scope, entry], &[])?
                }
            });
        }
        let entries = self.array(entries)?;
        let name = self.name(&Name::from_components(
            crate::source_extensions::CUSTOM_ELIMINATOR_EXTENSION.split('.'),
        ))?;
        self.ctor(0, vec![name, entries], &[])
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::region::{OleanView, WalkBudget};
    use crate::source_extensions::{self, DecodeLimits};

    fn n(text: &str) -> Name {
        Name::from_components(text.split('.'))
    }
    fn input() -> ModuleWriteInput<'static> {
        ModuleWriteInput {
            is_module: false,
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

    #[test]
    fn custom_eliminators_roundtrip_global_and_scoped_rows_and_reject_invalid_shapes() {
        let rows = vec![
            CustomEliminatorEntry {
                induction: false,
                type_names: vec![n("Decidable")],
                elim_name: n("Decidable.falseTrueCases"),
                scope: None,
            },
            CustomEliminatorEntry {
                induction: true,
                type_names: vec![n("Nat"), n("Bool")],
                elim_name: n("Custom.elim"),
                scope: Some(n("Mode.Elim")),
            },
        ];
        let metadata = SourceMetadata {
            custom_eliminators: rows.clone(),
            ..SourceMetadata::default()
        };
        for version in crate::format::OLEAN_ACCEPTED_VERSIONS {
            let encoded = encode_module_with_source_metadata(
                input(),
                &metadata,
                header(*version),
                WriteBudget::default(),
            )
            .unwrap();
            let blocks = OleanView::parse(&encoded.bytes)
                .unwrap()
                .extension_payloads(WalkBudget::default(), 4 << 20)
                .unwrap();
            let decoded = source_extensions::decode(&blocks, DecodeLimits::default()).unwrap();
            assert_eq!(decoded.custom_eliminators, rows);
            assert!(decoded.uninterpreted.is_empty());
            let mut namespaces = vec![n("Mode"), n("Mode.Elim")];
            namespaces.sort_by(Name::quick_cmp);
            assert_eq!(decoded.namespaces, namespaces);
        }
        for invalid in [
            CustomEliminatorEntry {
                induction: false,
                type_names: vec![],
                elim_name: n("E"),
                scope: None,
            },
            CustomEliminatorEntry {
                induction: false,
                type_names: vec![Name::anonymous()],
                elim_name: n("E"),
                scope: None,
            },
            CustomEliminatorEntry {
                induction: false,
                type_names: vec![n("T")],
                elim_name: Name::anonymous(),
                scope: None,
            },
            CustomEliminatorEntry {
                induction: false,
                type_names: vec![n("T")],
                elim_name: n("E"),
                scope: Some(Name::anonymous()),
            },
        ] {
            assert!(
                encode_module_with_source_metadata(
                    input(),
                    &SourceMetadata {
                        custom_eliminators: vec![invalid],
                        ..SourceMetadata::default()
                    },
                    header(crate::format::OLEAN_ACCEPTED_VERSIONS[0]),
                    WriteBudget::default(),
                )
                .is_err()
            );
        }
    }
}
