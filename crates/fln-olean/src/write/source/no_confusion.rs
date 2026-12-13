//! Encode the pin's MapDeclarationExtension NoConfusionInfo.
use super::*;
use crate::source_extensions::{NoConfusionEntry, NoConfusionInfo};

impl Encoder {
    fn no_confusion_entry(&mut self, row: &NoConfusionEntry) -> WResult<Obj> {
        let info = match row.info {
            NoConfusionInfo::Regular { arity, lhs, rhs } => {
                let mut fields = (0..layout::NO_CONFUSION_REGULAR_POINTERS)
                    .map(|_| Obj::mk_nat(0))
                    .collect::<Vec<_>>();
                fields[layout::NO_CONFUSION_REGULAR_ARITY] = self.nat_u64(u64::from(arity))?;
                fields[layout::NO_CONFUSION_REGULAR_LHS] = self.nat_u64(u64::from(lhs))?;
                fields[layout::NO_CONFUSION_REGULAR_RHS] = self.nat_u64(u64::from(rhs))?;
                self.ctor(layout::NO_CONFUSION_REGULAR, fields, &[])?
            }
            NoConfusionInfo::PerCtor { arity, fields } => {
                let mut args = (0..layout::NO_CONFUSION_PER_CTOR_POINTERS)
                    .map(|_| Obj::mk_nat(0))
                    .collect::<Vec<_>>();
                args[layout::NO_CONFUSION_PER_CTOR_ARITY] = self.nat_u64(u64::from(arity))?;
                args[layout::NO_CONFUSION_PER_CTOR_FIELDS] = self.nat_u64(u64::from(fields))?;
                self.ctor(layout::NO_CONFUSION_PER_CTOR, args, &[])?
            }
        };
        let mut pair = (0..layout::PROD_POINTERS)
            .map(|_| Obj::mk_nat(0))
            .collect::<Vec<_>>();
        pair[layout::PROD_FST] = self.name(&row.declaration)?;
        pair[layout::PROD_SND] = info;
        self.ctor(0, pair, &[])
    }

    pub(super) fn no_confusion_block(&mut self, rows: &[NoConfusionEntry]) -> WResult<Obj> {
        self.source_array_bound(rows.len())?;
        let mut sorted = rows.iter().collect::<Vec<_>>();
        sorted.sort_by(|left, right| left.declaration.quick_cmp(&right.declaration));
        if sorted
            .iter()
            .any(|row| row.declaration.is_anonymous() || !row.info.valid())
            || sorted
                .windows(2)
                .any(|pair| pair[0].declaration == pair[1].declaration)
        {
            return Err(WriteError::Contract {
                what: "invalid or duplicate no-confusion metadata",
            });
        }
        let mut entries = Vec::with_capacity(sorted.len());
        for row in sorted {
            entries.push(self.no_confusion_entry(row)?);
        }
        let entries = self.array(entries)?;
        let name = self.name(&Name::from_components(
            layout::NO_CONFUSION_EXTENSION.split('.'),
        ))?;
        self.ctor(0, vec![name, entries], &[])
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::region::{OleanView, OpaqueExtensionBlock, WalkBudget};
    use crate::source_extensions::{self, DecodeError, DecodeLimits};
    use crate::write::source::tests::{header, input};
    use fln_rt::convert::inject_name;
    use fln_rt::region::compact;

    fn encode(rows: Vec<NoConfusionEntry>, budget: WriteBudget) -> WResult<EncodedModule> {
        encode_module_with_source_metadata(
            input(),
            &SourceMetadata {
                no_confusion: rows,
                ..Default::default()
            },
            header(),
            budget,
        )
    }

    #[test]
    fn map_is_order_independent_bounded_and_strictly_sorted() {
        let family = NoConfusionEntry {
            declaration: Name::from_components(["Box", "noConfusion"]),
            info: NoConfusionInfo::Regular {
                arity: 7,
                lhs: 2,
                rhs: 4,
            },
        };
        let ctor = NoConfusionEntry {
            declaration: Name::from_components(["Box", "mk", "noConfusion"]),
            info: NoConfusionInfo::PerCtor {
                arity: 5,
                fields: 0,
            },
        };
        let mut rows = vec![family.clone(), ctor.clone()];
        let encoded = encode(rows.clone(), WriteBudget::default()).unwrap();
        rows.reverse();
        assert_eq!(
            encode(rows.clone(), WriteBudget::default()).unwrap().bytes,
            encoded.bytes
        );
        let mut blocks = OleanView::parse(&encoded.bytes)
            .unwrap()
            .extension_payloads(WalkBudget::default(), 1 << 20)
            .unwrap();
        assert_eq!(blocks.len(), 1);
        assert_eq!(
            blocks[0].name,
            Name::from_components(["Lean", "noConfusionExt"])
        );
        rows.sort_by(|a, b| a.declaration.quick_cmp(&b.declaration));
        assert_eq!(
            source_extensions::decode(&blocks, DecodeLimits::default())
                .unwrap()
                .no_confusion,
            rows
        );
        let budget = WriteBudget {
            max_bytes: encoded.report.file_bytes,
            max_objects: encoded.report.runtime_objects - 1,
        };
        assert!(matches!(
            encode(rows, budget),
            Err(WriteError::Budget { .. })
        ));
        let limits = DecodeLimits {
            max_entries: 1,
            ..Default::default()
        };
        assert!(
            source_extensions::decode(&blocks, limits)
                .unwrap_err()
                .is_resource()
        );
        blocks[0].entries.reverse();
        assert!(matches!(
            source_extensions::decode(&blocks, DecodeLimits::default()),
            Err(DecodeError::Shape { .. })
        ));
        blocks[0].entries[0] = blocks[0].entries[1].clone();
        assert!(matches!(
            source_extensions::decode(&blocks, DecodeLimits::default()),
            Err(DecodeError::Shape { .. })
        ));
        for invalid in [
            vec![ctor.clone(), ctor],
            vec![NoConfusionEntry {
                declaration: Name::anonymous(),
                ..family.clone()
            }],
            vec![NoConfusionEntry {
                info: NoConfusionInfo::Regular {
                    arity: 4,
                    lhs: u32::MAX,
                    rhs: 2,
                },
                ..family
            }],
        ] {
            assert!(matches!(
                encode(invalid, WriteBudget::default()),
                Err(WriteError::Contract { .. })
            ));
        }
    }

    #[test]
    fn malformed_wire_descriptors_never_become_compiler_tags() {
        let decl = Name::from_components(["Box", "mk", "noConfusion"]);
        for info in [
            Obj::mk_nat(0),
            Obj::mk_ctor(9, vec![Obj::mk_nat(4), Obj::mk_nat(1)], &[]),
            Obj::mk_ctor(layout::NO_CONFUSION_PER_CTOR, vec![Obj::mk_nat(4)], &[]),
            Obj::mk_ctor(
                layout::NO_CONFUSION_PER_CTOR,
                vec![Obj::mk_nat(4), Obj::mk_nat(2)],
                &[],
            ),
            Obj::mk_ctor(
                layout::NO_CONFUSION_REGULAR,
                vec![Obj::mk_nat(7), Obj::mk_nat(2), Obj::mk_nat(3)],
                &[],
            ),
        ] {
            let pair = Obj::mk_ctor(0, vec![inject_name(&decl), info], &[]);
            let blocks = [OpaqueExtensionBlock {
                name: Name::from_components(layout::NO_CONFUSION_EXTENSION.split('.')),
                entries: vec![compact(&pair, 0).unwrap()],
            }];
            assert!(matches!(
                source_extensions::decode(&blocks, DecodeLimits::default()),
                Err(DecodeError::Shape { .. })
            ));
        }
    }
}
