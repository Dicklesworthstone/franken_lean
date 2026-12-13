//! Decode `Lean.Meta.customEliminatorExt` entries (vendored
//! `src/Lean/Meta/Tactic/ElimInfo.lean:135-155`,
//! `stage0/stdlib/Lean/Meta/Tactic/ElimInfo.c:8529-8546`).
use super::*;

pub const CUSTOM_ELIMINATOR_EXTENSION: &str = "Lean.Meta.customEliminatorExt";

/// One chronological `customEliminatorExt` registration (`ScopedEnvExtension.Entry`
/// wrapping `Lean.Meta.CustomEliminator`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CustomEliminatorEntry {
    pub induction: bool,
    pub type_names: Vec<Name>,
    pub elim_name: Name,
    /// Scoped registrations remain dormant until their namespace is activated.
    pub scope: Option<Name>,
}

impl Reader {
    pub(super) fn custom_eliminator(
        &mut self,
        obj: &Obj,
    ) -> Result<CustomEliminatorEntry, DecodeError> {
        if obj.is_scalar() {
            return Err(shape("custom-eliminator entry lacks its scope wrapper"));
        }
        let (scope, entry) = match obj.obj_tag() as u8 {
            format::SCOPE_GLOBAL => {
                constructor(obj, format::SCOPE_GLOBAL, 1)?;
                (None, field(obj, 0)?)
            }
            format::SCOPE_SCOPED => {
                constructor(obj, format::SCOPE_SCOPED, 2)?;
                let scope = self.name(&field(obj, 0)?)?;
                if scope.is_anonymous() {
                    return Err(shape("anonymous custom-eliminator scope"));
                }
                (Some(scope), field(obj, 1)?)
            }
            _ => return Err(shape("unknown custom-eliminator scope tag")),
        };
        // `CustomEliminator` (`ctor(0, 2, 1)`):
        //   field 0: `typeNames : Array Name`
        //   field 1: `elimName : Name`
        //   scalar[0] at byte offset 16: `induction : Bool`
        constructor(&entry, 0, 2)?;
        let induction = match entry
            .try_ctor_scalar_u64(2 * 8)
            .ok_or_else(|| shape("missing CustomEliminator induction flag"))?
            as u8
        {
            0 => false,
            1 => true,
            _ => return Err(shape("invalid CustomEliminator induction flag")),
        };
        let type_names_obj = field(&entry, 0)?;
        let count = array_length(&type_names_obj)?;
        if count == 0 {
            return Err(shape("custom-eliminator entry has empty typeNames"));
        }
        self.indices_left = self
            .indices_left
            .checked_sub(count)
            .ok_or_else(|| limit("custom-eliminator target names"))?;
        let mut type_names = Vec::with_capacity(count);
        for i in 0..count {
            let type_name = self.name(&type_names_obj.array_child(i))?;
            if type_name.is_anonymous() {
                return Err(shape("anonymous custom-eliminator target type"));
            }
            type_names.push(type_name);
        }
        let elim_name = self.name(&field(&entry, 1)?)?;
        if elim_name.is_anonymous() {
            return Err(shape("anonymous custom-eliminator declaration"));
        }
        Ok(CustomEliminatorEntry {
            induction,
            type_names,
            elim_name,
            scope,
        })
    }
}
