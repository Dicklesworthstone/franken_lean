//! The pin's complete scoped parser journal, in its original registration order.
//! Parser bodies are checked declarations, not serialized runtime closures.
use super::*;

impl Encoder {
    pub(super) fn parser_block(&mut self, rows: &[ParserEntry]) -> WResult<Obj> {
        self.source_array_bound(rows.len())?;
        let mut entries = Vec::with_capacity(rows.len());
        for row in rows {
            let valid_name = |name: &Name| {
                if name.is_anonymous() {
                    Err(WriteError::Contract {
                        what: "anonymous parser metadata name",
                    })
                } else {
                    Ok(())
                }
            };
            if let Some(scope) = &row.scope {
                valid_name(scope)?;
            }
            let entry = match &row.kind {
                ParserEntryKind::Token(token) => {
                    let token = self.string(token)?;
                    self.ctor(layout::PARSER_ENTRY_TOKEN, vec![token], &[])?
                }
                ParserEntryKind::Kind(kind) => {
                    valid_name(kind)?;
                    let kind = self.name(kind)?;
                    self.ctor(layout::PARSER_ENTRY_KIND, vec![kind], &[])?
                }
                ParserEntryKind::Category {
                    category,
                    declaration,
                    behavior,
                } => {
                    valid_name(category)?;
                    valid_name(declaration)?;
                    let mut fields = (0..layout::PARSER_CATEGORY_POINTERS)
                        .map(|_| Obj::mk_nat(0))
                        .collect::<Vec<_>>();
                    fields[layout::PARSER_CATEGORY_CAT_NAME] = self.name(category)?;
                    fields[layout::PARSER_CATEGORY_DECL_NAME] = self.name(declaration)?;
                    let mut scalars = [0; layout::PARSER_CATEGORY_SCALAR_BYTES];
                    scalars[layout::PARSER_CATEGORY_BEHAVIOR_SCALAR] = match behavior {
                        LeadingIdentBehavior::Default => layout::PARSER_IDENT_DEFAULT,
                        LeadingIdentBehavior::Symbol => layout::PARSER_IDENT_SYMBOL,
                        LeadingIdentBehavior::Both => layout::PARSER_IDENT_BOTH,
                    };
                    self.ctor(layout::PARSER_ENTRY_CATEGORY, fields, &scalars)?
                }
                ParserEntryKind::Parser {
                    category,
                    declaration,
                    priority,
                } => {
                    valid_name(category)?;
                    valid_name(declaration)?;
                    let mut fields = (0..layout::PARSER_PARSER_POINTERS)
                        .map(|_| Obj::mk_nat(0))
                        .collect::<Vec<_>>();
                    fields[layout::PARSER_PARSER_CAT_NAME] = self.name(category)?;
                    fields[layout::PARSER_PARSER_DECL_NAME] = self.name(declaration)?;
                    fields[layout::PARSER_PARSER_PRIO] = self.nat_u64(u64::from(*priority))?;
                    self.ctor(layout::PARSER_ENTRY_PARSER, fields, &[])?
                }
            };
            entries.push(match &row.scope {
                None => self.ctor(layout::SCOPE_GLOBAL, vec![entry], &[])?,
                Some(scope) => {
                    let scope = self.name(scope)?;
                    self.ctor(layout::SCOPE_SCOPED, vec![scope, entry], &[])?
                }
            });
        }
        let entries = self.array(entries)?;
        let name = self.name(&crate::source_extensions::parsers::extension_name())?;
        self.ctor(0, vec![name, entries], &[])
    }
}
