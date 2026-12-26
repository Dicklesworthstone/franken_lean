//! The pin's table of the axioms behind each exported declaration, sorted by Name.quickLt and
//! uniform across the logical companions. The caller supplies a row for every exported declaration.
use super::*;
use crate::source_extensions::{ExportedAxiomsEntry, exported_axioms_extension_name};

impl Encoder {
    pub(super) fn exported_axioms_block(&mut self, rows: &[ExportedAxiomsEntry]) -> WResult<Obj> {
        self.source_array_bound(rows.len())?;
        let mut sorted: Vec<_> = rows.iter().collect();
        sorted.sort_by(|left, right| left.declaration.quick_cmp(&right.declaration));
        if sorted
            .iter()
            .any(|row| row.declaration.is_anonymous() || row.axioms.iter().any(Name::is_anonymous))
            || sorted
                .windows(2)
                .any(|pair| pair[0].declaration == pair[1].declaration)
        {
            return Err(WriteError::Contract {
                what: "anonymous or duplicate name in the exported axioms",
            });
        }
        let mut entries = Vec::with_capacity(sorted.len());
        for row in sorted {
            let mut fields = (0..layout::PROD_POINTERS)
                .map(|_| Obj::mk_nat(0))
                .collect::<Vec<_>>();
            fields[layout::PROD_FST] = self.name(&row.declaration)?;
            self.source_array_bound(row.axioms.len())?;
            let axioms = row
                .axioms
                .iter()
                .map(|axiom| self.name(axiom))
                .collect::<WResult<_>>()?;
            fields[layout::PROD_SND] = self.array(axioms)?;
            entries.push(self.ctor(0, fields, &[])?);
        }
        let entries = self.array(entries)?;
        let name = self.name(&exported_axioms_extension_name())?;
        self.ctor(0, vec![name, entries], &[])
    }
}

#[cfg(test)]
mod tests;
