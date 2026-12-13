//! Untrusted compiler descriptors from Lean's declaration-owned no-confusion map.
use super::*;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NoConfusionEntry {
    pub declaration: Name,
    pub info: NoConfusionInfo,
}

/// Arity excludes the final continuation. Per-constructor fields count only
/// equalities passed to that continuation, excluding proof-irrelevant fields.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NoConfusionInfo {
    Regular { arity: u32, lhs: u32, rhs: u32 },
    PerCtor { arity: u32, fields: u32 },
}

impl NoConfusionInfo {
    /// Necessary bounds from Meta/Constructions/NoConfusion.lean. These do
    /// not establish that a declaration is a genuine generated definition.
    pub(crate) fn valid(self) -> bool {
        match self {
            Self::Regular { arity, lhs, rhs } => {
                lhs > 0
                    && lhs.checked_mul(2) == Some(rhs)
                    && lhs.checked_mul(3).and_then(|n| n.checked_add(1)) == Some(arity)
            }
            // At least a motive, two field lists and a major equality.
            Self::PerCtor { arity, fields } => arity >= 4 && fields <= (arity - 2) / 2,
        }
    }
}

impl Reader {
    pub(super) fn no_confusion(&mut self, obj: &Obj) -> Result<NoConfusionEntry, DecodeError> {
        constructor(obj, 0, format::PROD_POINTERS)?;
        let declaration = self.name(&field(obj, format::PROD_FST)?)?;
        let value = field(obj, format::PROD_SND)?;
        if declaration.is_anonymous() || value.is_scalar() {
            return Err(shape("invalid no-confusion entry"));
        }
        let nat = |slot| natural(&field(&value, slot)?);
        let info = match value.obj_tag() {
            tag if tag == usize::from(format::NO_CONFUSION_REGULAR) => {
                constructor(
                    &value,
                    format::NO_CONFUSION_REGULAR,
                    format::NO_CONFUSION_REGULAR_POINTERS,
                )?;
                NoConfusionInfo::Regular {
                    arity: nat(format::NO_CONFUSION_REGULAR_ARITY)?,
                    lhs: nat(format::NO_CONFUSION_REGULAR_LHS)?,
                    rhs: nat(format::NO_CONFUSION_REGULAR_RHS)?,
                }
            }
            tag if tag == usize::from(format::NO_CONFUSION_PER_CTOR) => {
                constructor(
                    &value,
                    format::NO_CONFUSION_PER_CTOR,
                    format::NO_CONFUSION_PER_CTOR_POINTERS,
                )?;
                NoConfusionInfo::PerCtor {
                    arity: nat(format::NO_CONFUSION_PER_CTOR_ARITY)?,
                    fields: nat(format::NO_CONFUSION_PER_CTOR_FIELDS)?,
                }
            }
            _ => return Err(shape("unknown no-confusion constructor")),
        };
        if !info.valid() {
            return Err(shape("inconsistent no-confusion descriptor"));
        }
        Ok(NoConfusionEntry { declaration, info })
    }
}
