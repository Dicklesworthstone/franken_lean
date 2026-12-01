//! The pin's original-constant-kind map, sorted by Name.quickCmp and uniform
//! across logical companion views. The caller binds rows to checked owners.
use super::*;
use crate::source_extensions::{OriginalConstKindEntry, original_const_kind_extension_name};

impl Encoder {
    pub(super) fn original_const_kinds_block(
        &mut self,
        rows: &[OriginalConstKindEntry],
    ) -> WResult<Obj> {
        self.source_array_bound(rows.len())?;
        let mut sorted: Vec<_> = rows.iter().collect();
        sorted.sort_by(|left, right| left.declaration.quick_cmp(&right.declaration));
        if sorted.iter().any(|row| row.declaration.is_anonymous())
            || sorted
                .windows(2)
                .any(|pair| pair[0].declaration == pair[1].declaration)
        {
            return Err(WriteError::Contract {
                what: "anonymous or duplicate original constant-kind declaration",
            });
        }
        let mut entries = Vec::with_capacity(sorted.len());
        for row in sorted {
            let mut fields = (0..layout::PROD_POINTERS)
                .map(|_| Obj::mk_nat(0))
                .collect::<Vec<_>>();
            fields[layout::PROD_FST] = self.name(&row.declaration)?;
            fields[layout::PROD_SND] = Obj::mk_nat(row.kind.tag());
            entries.push(self.ctor(0, fields, &[])?);
        }
        let entries = self.array(entries)?;
        let name = self.name(&original_const_kind_extension_name())?;
        self.ctor(0, vec![name, entries], &[])
    }
}

#[cfg(test)]
mod tests;
