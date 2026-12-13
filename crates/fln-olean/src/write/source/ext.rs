//! The pin's chronological global/scoped extensionality-theorem registrations.
use super::*;

impl Encoder {
    pub(super) fn ext_block(&mut self, rows: &[ExtEntry]) -> WResult<Obj> {
        self.source_array_bound(rows.len())?;
        let mut entries = Vec::with_capacity(rows.len());
        for row in rows {
            if row.declaration.is_anonymous() || row.scope.as_ref().is_some_and(Name::is_anonymous)
            {
                return Err(WriteError::Contract {
                    what: "anonymous extensionality declaration or scope",
                });
            }
            let declaration = self.name(&row.declaration)?;
            let priority = self.nat_u64(u64::from(row.priority))?;
            let keys = self.discr_tree_keys(&row.keys)?;
            let mut fields = (0..layout::EXT_POINTERS)
                .map(|_| Obj::mk_nat(0))
                .collect::<Vec<_>>();
            fields[layout::EXT_DECL_NAME] = declaration;
            fields[layout::EXT_PRIORITY] = priority;
            fields[layout::EXT_KEYS] = keys;
            let entry = self.ctor(0, fields, &[])?;
            entries.push(match &row.scope {
                None => self.ctor(layout::SCOPE_GLOBAL, vec![entry], &[])?,
                Some(scope) => {
                    let scope = self.name(scope)?;
                    self.ctor(layout::SCOPE_SCOPED, vec![scope, entry], &[])?
                }
            });
        }
        let entries = self.array(entries)?;
        let name = self.name(&Name::from_components(layout::EXT_EXTENSION.split('.')))?;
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
    fn ext_rows_keep_priorities_scopes_paths_and_duplicates() {
        let first = ExtEntry {
            declaration: n("StateT.ext"),
            priority: 1000,
            keys: vec![
                DiscrTreeKey::Const(n("StateT"), 3),
                DiscrTreeKey::Star,
                DiscrTreeKey::Star,
                DiscrTreeKey::Star,
            ],
            scope: None,
        };
        let second = ExtEntry {
            declaration: n("Custom.ext"),
            priority: 2500,
            keys: vec![DiscrTreeKey::Arrow, DiscrTreeKey::Star],
            scope: Some(n("Mode.Ext")),
        };
        let metadata = SourceMetadata {
            exts: vec![first.clone(), second.clone(), first.clone()],
            ..SourceMetadata::default()
        };
        let encoded = encode_module_with_source_metadata(
            input(),
            &metadata,
            header(2),
            WriteBudget::default(),
        )
        .unwrap();
        let blocks = OleanView::parse(&encoded.bytes)
            .unwrap()
            .extension_payloads(WalkBudget::default(), 4 << 20)
            .unwrap();
        let decoded = source_extensions::decode(&blocks, DecodeLimits::default()).unwrap();
        assert_eq!(
            decoded.exts,
            vec![first, second.clone(), metadata.exts[2].clone()]
        );
        assert!(decoded.uninterpreted.is_empty());
        assert!(decoded.namespaces.contains(&n("Mode.Ext")));
    }

    #[test]
    fn ext_writer_rejects_anonymous_declaration_or_scope() {
        for bad in [
            ExtEntry {
                declaration: Name::anonymous(),
                priority: 1000,
                keys: vec![DiscrTreeKey::Other],
                scope: None,
            },
            ExtEntry {
                declaration: n("Good.ext"),
                priority: 1000,
                keys: vec![DiscrTreeKey::Other],
                scope: Some(Name::anonymous()),
            },
        ] {
            let metadata = SourceMetadata {
                exts: vec![bad],
                ..SourceMetadata::default()
            };
            let error = encode_module_with_source_metadata(
                input(),
                &metadata,
                header(2),
                WriteBudget::default(),
            )
            .unwrap_err();
            assert!(matches!(error, WriteError::Contract { .. }));
        }
    }
}
