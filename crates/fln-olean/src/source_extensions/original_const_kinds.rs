//! Original declaration kinds retained when an exported definition becomes an axiom.
//!
//! These entries describe already checked declarations. They never provide a
//! body, admit a declaration, or establish executable ownership.
use super::*;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OriginalConstKind {
    Defn,
    Thm,
    Axiom,
    Opaque,
    Quot,
    Induct,
    Ctor,
    Recursor,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OriginalConstKindEntry {
    pub declaration: Name,
    pub kind: OriginalConstKind,
}

/// The pin's private map identity, preserving its numeric name component.
pub fn original_const_kind_extension_name() -> Name {
    let module = Name::from_components(format::ORIGINAL_CONST_KIND_EXTENSION_MODULE.split('.'));
    let prefix = Name::from_components([format::STRUCTURE_PRIVATE_HEADER]).append_core(&module);
    Name::num(prefix, format::ORIGINAL_CONST_KIND_EXTENSION_PRIVATE_INDEX).append_core(
        &Name::from_components(format::ORIGINAL_CONST_KIND_EXTENSION_DECLARATION.split('.')),
    )
}

impl OriginalConstKind {
    pub(crate) const fn tag(self) -> usize {
        match self {
            Self::Defn => format::ORIGINAL_CONST_KIND_DEFN,
            Self::Thm => format::ORIGINAL_CONST_KIND_THM,
            Self::Axiom => format::ORIGINAL_CONST_KIND_AXIOM,
            Self::Opaque => format::ORIGINAL_CONST_KIND_OPAQUE,
            Self::Quot => format::ORIGINAL_CONST_KIND_QUOT,
            Self::Induct => format::ORIGINAL_CONST_KIND_INDUCT,
            Self::Ctor => format::ORIGINAL_CONST_KIND_CTOR,
            Self::Recursor => format::ORIGINAL_CONST_KIND_RECURSOR,
        }
    }

    fn from_tag(tag: usize) -> Result<Self, DecodeError> {
        Ok(match tag {
            format::ORIGINAL_CONST_KIND_DEFN => Self::Defn,
            format::ORIGINAL_CONST_KIND_THM => Self::Thm,
            format::ORIGINAL_CONST_KIND_AXIOM => Self::Axiom,
            format::ORIGINAL_CONST_KIND_OPAQUE => Self::Opaque,
            format::ORIGINAL_CONST_KIND_QUOT => Self::Quot,
            format::ORIGINAL_CONST_KIND_INDUCT => Self::Induct,
            format::ORIGINAL_CONST_KIND_CTOR => Self::Ctor,
            format::ORIGINAL_CONST_KIND_RECURSOR => Self::Recursor,
            _ => return Err(shape("unknown original constant kind")),
        })
    }
}

impl Reader {
    pub(super) fn original_const_kind(
        &mut self,
        object: &Obj,
    ) -> Result<OriginalConstKindEntry, DecodeError> {
        constructor(object, 0, format::PROD_POINTERS)?;
        let kind = field(object, format::PROD_SND)?;
        if !kind.is_scalar() {
            return Err(shape("original constant kind is not an enumeration value"));
        }
        Ok(OriginalConstKindEntry {
            declaration: self.name(&field(object, format::PROD_FST)?)?,
            kind: OriginalConstKind::from_tag(kind.unbox())?,
        })
    }
}
