//! Data-only parser attribute builders from the pin's attribute extension.
//!
//! This decoder accepts the exact `parserAttr` builder and its two Name
//! arguments. Rows retain their module order. Decoding neither registers an
//! attribute handler nor authorizes the referenced category declaration.
use super::{DecodeError, DecodeLimits, Refusal, constructor, field, format, limit, shape};
use crate::region::OpaqueExtensionBlock;
use fln_core::name::Name;
use fln_rt::convert::Conversion;
use fln_rt::obj::Obj;
use fln_rt::region::{audit, materialize};
use std::collections::BTreeSet;

pub use format::ATTRIBUTE_EXTENSION;

/// One explicit parser attribute factory registration. Its reference is data,
/// not a checked owner; importers must bind it to the actual category journal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParserAttributeEntry {
    pub attribute: Name,
    pub category: Name,
    pub declaration: Name,
}

/// The pin's unscoped persistent attribute-builder extension identity.
pub fn extension_name() -> Name {
    Name::from_components(ATTRIBUTE_EXTENSION.split('.'))
}

/// Decode complete selected builder journals. Unrelated extension families
/// remain inert; unsupported builders in this extension refuse the whole batch.
pub fn decode(
    blocks: &[OpaqueExtensionBlock],
    limits: DecodeLimits,
) -> Result<Vec<ParserAttributeEntry>, DecodeError> {
    Decoder::new(limits).decode(blocks)
}

/// Module batches share byte, object, list-cell and Name walk allowances.
/// A refused batch poisons this decoder and never exposes a decoded prefix.
pub struct Decoder {
    remaining: DecodeLimits,
    conversion: Conversion,
    refusal: Option<Refusal>,
}

impl Decoder {
    pub fn new(limits: DecodeLimits) -> Self {
        Self {
            remaining: limits,
            conversion: Conversion::new(),
            refusal: None,
        }
    }

    pub fn remaining_limits(&self) -> DecodeLimits {
        self.remaining
    }

    pub fn decode(
        &mut self,
        blocks: &[OpaqueExtensionBlock],
    ) -> Result<Vec<ParserAttributeEntry>, DecodeError> {
        if let Some(refusal) = self.refusal {
            return Err(match refusal {
                Refusal::Resource => limit("parser attribute decoder after resource exhaustion"),
                Refusal::Malformed => shape("parser attribute decoder reused after refusal"),
            });
        }
        let result = self.decode_batch(blocks);
        if let Err(error) = &result {
            self.refusal = Some(if error.is_resource() {
                Refusal::Resource
            } else {
                Refusal::Malformed
            });
        }
        result
    }

    fn decode_batch(
        &mut self,
        blocks: &[OpaqueExtensionBlock],
    ) -> Result<Vec<ParserAttributeEntry>, DecodeError> {
        let wanted = extension_name();
        let mut seen = BTreeSet::new();
        let mut entries = Vec::new();
        for block in blocks {
            if !seen.insert(&block.name) {
                return Err(shape("duplicate parser attribute extension block"));
            }
            if block.name != wanted {
                continue;
            }
            self.remaining.max_entries = self
                .remaining
                .max_entries
                .checked_sub(block.entries.len())
                .ok_or_else(|| limit("parser attribute rows"))?;
            entries
                .try_reserve_exact(block.entries.len())
                .map_err(|_| limit("parser attribute row allocation"))?;
            for payload in &block.entries {
                self.remaining.max_bytes = self
                    .remaining
                    .max_bytes
                    .checked_sub(payload.len())
                    .ok_or_else(|| limit("parser attribute payload bytes"))?;
                let audited = audit(payload, 0).map_err(DecodeError::Region)?;
                self.remaining.max_objects = self
                    .remaining
                    .max_objects
                    .checked_sub(audited.objects)
                    .ok_or_else(|| limit("parser attribute objects"))?;
                let object = materialize(payload, 0).map_err(DecodeError::Region)?;
                entries.push(self.entry(&object)?);
            }
        }
        Ok(entries)
    }

    fn name(&mut self, object: &Obj) -> Result<Name, DecodeError> {
        let name = self
            .conversion
            .project_name(object)
            .map_err(DecodeError::Conversion)?;
        if name.is_anonymous() {
            return Err(shape("anonymous parser attribute metadata name"));
        }
        Ok(name)
    }

    fn name_argument(&mut self, cursor: &mut Obj) -> Result<Name, DecodeError> {
        pointer_constructor(cursor, format::LIST_CONS, format::LIST_CONS_POINTERS)?;
        self.remaining.max_entries = self
            .remaining
            .max_entries
            .checked_sub(1)
            .ok_or_else(|| limit("parser attribute argument cells"))?;
        let value = field(cursor, format::LIST_CONS_HEAD)?;
        pointer_constructor(
            &value,
            format::DATA_VALUE_NAME_TAG,
            format::DATA_VALUE_NAME_POINTERS,
        )?;
        let name = self.name(&field(&value, format::DATA_VALUE_NAME_VALUE)?)?;
        *cursor = field(cursor, format::LIST_CONS_TAIL)?;
        Ok(name)
    }

    fn entry(&mut self, object: &Obj) -> Result<ParserAttributeEntry, DecodeError> {
        pointer_constructor(
            object,
            format::ATTRIBUTE_ENTRY_TAG,
            format::ATTRIBUTE_ENTRY_POINTERS,
        )?;
        let builder = self.name(&field(object, format::ATTRIBUTE_ENTRY_BUILDER_ID)?)?;
        if builder != Name::str(Name::anonymous(), format::PARSER_ATTRIBUTE_BUILDER) {
            return Err(shape("unsupported attribute implementation builder"));
        }
        let declaration = self.name(&field(object, format::ATTRIBUTE_ENTRY_REF)?)?;
        let mut arguments = field(object, format::ATTRIBUTE_ENTRY_ARGS)?;
        let attribute = self.name_argument(&mut arguments)?;
        let category = self.name_argument(&mut arguments)?;
        if !arguments.is_scalar() || arguments.unbox() != usize::from(format::LIST_NIL) {
            return Err(shape(
                "parser attribute builder requires exactly two Name arguments",
            ));
        }
        Ok(ParserAttributeEntry {
            attribute,
            category,
            declaration,
        })
    }
}

fn pointer_constructor(object: &Obj, tag: u8, pointers: usize) -> Result<(), DecodeError> {
    constructor(object, tag, pointers)?;
    let expected =
        std::mem::size_of::<fln_rt::obj::Header>() + pointers * std::mem::size_of::<usize>();
    if object.byte_size() != expected {
        return Err(shape("unexpected scalar payload in parser attribute data"));
    }
    Ok(())
}
