//! Lean.Meta.eqnOptionsExt is a MapDeclarationExtension searched by Name.quickLt.
use super::*;
use fln_core::options::EquationOptions;

impl Encoder {
    pub(super) fn equation_options_block(
        &mut self,
        rows: &[(Name, EquationOptions)],
    ) -> WResult<Obj> {
        self.source_array_bound(rows.len())?;
        let mut rows: Vec<_> = rows.iter().collect();
        rows.sort_by(|a, b| a.0.quick_cmp(&b.0));
        if rows.windows(2).any(|rs| rs[0].0 == rs[1].0) {
            return Err(WriteError::Contract {
                what: "duplicate equation option declaration",
            });
        }
        let mut entries = Vec::with_capacity(rows.len());
        for (decl, options) in rows {
            if decl.is_anonymous() || *options == EquationOptions::default() {
                return Err(WriteError::Contract {
                    what: "invalid equation option declaration or all-default policy",
                });
            }
            let mut values = Vec::new();
            for ((key, value), (_, default)) in options
                .entries()
                .into_iter()
                .zip(EquationOptions::default().entries())
            {
                if value != default {
                    let name = self.name(&Name::from_components(key.split('.')))?;
                    let value = self.data_value(&DataValue::OfBool(value))?;
                    values.push(self.ctor(0, vec![name, value], &[])?);
                }
            }
            let declaration = self.name(decl)?;
            let values = self.array(values)?;
            entries.push(self.ctor(0, vec![declaration, values], &[])?);
        }
        let entries = self.array(entries)?;
        let extension = self.name(&Name::from_components(
            crate::source_extensions::EQUATION_OPTIONS_EXTENSION.split('.'),
        ))?;
        self.ctor(0, vec![extension, entries], &[])
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::region::{OleanView, WalkBudget};
    use crate::source_extensions::{DecodeLimits, decode};

    #[test]
    fn equation_options_roundtrip_every_nondefault_combination_in_search_order() {
        let mut rows: Vec<_> = (1..8)
            .map(|bits| {
                (
                    Name::str(Name::anonymous(), format!("f{bits}")),
                    EquationOptions {
                        nonrecursive: bits & 1 == 0,
                        deep_recursive_split: bits & 2 == 0,
                        use_backward: bits & 4 != 0,
                    },
                )
            })
            .collect();
        let mut metadata = SourceMetadata {
            equation_options: rows.clone(),
            ..Default::default()
        };
        let encode = |data: &SourceMetadata| {
            encode_module_with_source_metadata(
                super::super::tests::input(),
                data,
                super::super::tests::header(),
                WriteBudget::default(),
            )
        };
        let bytes = encode(&metadata).unwrap().bytes;
        let blocks = OleanView::parse(&bytes)
            .unwrap()
            .extension_payloads(WalkBudget::default(), 1 << 20)
            .unwrap();
        rows.sort_by(|a, b| a.0.quick_cmp(&b.0));
        assert_eq!(
            decode(&blocks, DecodeLimits::default())
                .unwrap()
                .equation_options,
            rows
        );
        metadata.equation_options.reverse();
        assert_eq!(encode(&metadata).unwrap().bytes, bytes);
        metadata.equation_options.push(rows[0].clone());
        assert!(matches!(
            encode(&metadata),
            Err(WriteError::Contract { .. })
        ));
        metadata.equation_options = vec![(rows[0].0.clone(), EquationOptions::default())];
        assert!(matches!(
            encode(&metadata),
            Err(WriteError::Contract { .. })
        ));
    }
}
