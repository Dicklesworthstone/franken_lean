//! The pin's chronological global/scoped `simp` congruence-theorem registrations.
use super::*;

impl Encoder {
    pub(super) fn congr_block(&mut self, rows: &[CongrEntry]) -> WResult<Obj> {
        self.source_array_bound(rows.len())?;
        let mut entries = Vec::with_capacity(rows.len());
        for row in rows {
            if row.theorem_name.is_anonymous()
                || row.fun_name.is_anonymous()
                || row.scope.as_ref().is_some_and(Name::is_anonymous)
            {
                return Err(WriteError::Contract {
                    what: "anonymous congruence theorem, target function or scope",
                });
            }
            let theorem_name = self.name(&row.theorem_name)?;
            let fun_name = self.name(&row.fun_name)?;
            self.source_array_bound(row.hypotheses_pos.len())?;
            let mut positions = Vec::with_capacity(row.hypotheses_pos.len());
            for &pos in &row.hypotheses_pos {
                positions.push(self.nat_u64(u64::from(pos))?);
            }
            let hypotheses_pos = self.array(positions)?;
            let priority = self.nat_u64(u64::from(row.priority))?;
            let mut fields = (0..layout::CONGR_POINTERS)
                .map(|_| Obj::mk_nat(0))
                .collect::<Vec<_>>();
            fields[layout::CONGR_THEOREM_NAME] = theorem_name;
            fields[layout::CONGR_FUN_NAME] = fun_name;
            fields[layout::CONGR_HYPOTHESES_POS] = hypotheses_pos;
            fields[layout::CONGR_PRIORITY] = priority;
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
        let name = self.name(&Name::from_components(layout::CONGR_EXTENSION.split('.')))?;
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
    fn congr_rows_round_trip_with_scope_and_positions() {
        let first = CongrEntry {
            theorem_name: n("Option.pbind_congr"),
            fun_name: n("Option.pbind"),
            hypotheses_pos: vec![4, 7],
            priority: 1000,
            scope: None,
        };
        let second = CongrEntry {
            theorem_name: n("Demo.Scoped.my_congr"),
            fun_name: n("Demo.Scoped.f"),
            hypotheses_pos: vec![2],
            priority: 1200,
            scope: Some(n("Demo.Scoped")),
        };
        let metadata = SourceMetadata {
            congrs: vec![first.clone(), second.clone()],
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
        assert_eq!(decoded.congrs, vec![first, second]);
        assert!(decoded.uninterpreted.is_empty());
        assert!(
            decoded.namespaces.contains(&n("Demo.Scoped")),
            "scoped congr namespace must be registered"
        );
    }

    #[test]
    fn congr_writer_refuses_anonymous_names() {
        for bad in [
            CongrEntry {
                theorem_name: Name::anonymous(),
                fun_name: n("Option.pbind"),
                hypotheses_pos: vec![],
                priority: 1000,
                scope: None,
            },
            CongrEntry {
                theorem_name: n("Option.pbind_congr"),
                fun_name: Name::anonymous(),
                hypotheses_pos: vec![],
                priority: 1000,
                scope: None,
            },
            CongrEntry {
                theorem_name: n("Option.pbind_congr"),
                fun_name: n("Option.pbind"),
                hypotheses_pos: vec![],
                priority: 1000,
                scope: Some(Name::anonymous()),
            },
        ] {
            let metadata = SourceMetadata {
                congrs: vec![bad],
                ..SourceMetadata::default()
            };
            assert!(matches!(
                encode_module_with_source_metadata(
                    input(),
                    &metadata,
                    header(2),
                    WriteBudget::default(),
                ),
                Err(WriteError::Contract { .. })
            ));
        }
    }
}
