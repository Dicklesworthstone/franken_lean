//! The pin's scoped KeyedDeclsAttribute journal for executable source macros.
//! Keep chronological duplicates: later registrations take precedence at use.
use super::*;

impl Encoder {
    pub(super) fn macro_block(&mut self, rows: &[MacroEntry]) -> WResult<Obj> {
        self.source_array_bound(rows.len())?;
        let mut entries = Vec::with_capacity(rows.len());
        for row in rows {
            if [&row.key, &row.declaration]
                .into_iter()
                .chain(row.scope.iter())
                .any(Name::is_anonymous)
            {
                return Err(WriteError::Contract {
                    what: "anonymous macro metadata name",
                });
            }
            let mut fields = (0..layout::KEYED_ENTRY_POINTERS)
                .map(|_| Obj::mk_nat(0))
                .collect::<Vec<_>>();
            fields[layout::KEYED_ENTRY_KEY] = self.name(&row.key)?;
            fields[layout::KEYED_ENTRY_DECL_NAME] = self.name(&row.declaration)?;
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
        let extension =
            Name::from_components(crate::source_extensions::macros::MACRO_EXTENSION.split('.'));
        let name = self.name(&extension)?;
        self.ctor(0, vec![name, entries], &[])
    }
}

#[cfg(test)]
mod tests;
