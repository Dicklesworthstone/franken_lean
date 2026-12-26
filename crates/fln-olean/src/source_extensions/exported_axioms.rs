//! The axioms behind each declaration that a module exports.
//!
//! An exported theorem comes without its proof, so an importer cannot find out what the proof
//! depends on. The pin computes it where the proof is still at hand (`Lean.exportedAxiomsExt`).
//! These entries only describe checked declarations: they admit nothing, and nothing that admits
//! declarations reads them.
use super::*;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExportedAxiomsEntry {
    pub declaration: Name,
    /// In the order of the pin's `Name.lt`.
    pub axioms: Vec<Name>,
}

/// The pin's private table identity, preserving its numeric name component.
pub fn exported_axioms_extension_name() -> Name {
    let module = Name::from_components(format::EXPORTED_AXIOMS_EXTENSION_MODULE.split('.'));
    let prefix = Name::from_components([format::STRUCTURE_PRIVATE_HEADER]).append_core(&module);
    Name::num(prefix, format::EXPORTED_AXIOMS_EXTENSION_PRIVATE_INDEX).append_core(
        &Name::from_components(format::EXPORTED_AXIOMS_EXTENSION_DECLARATION.split('.')),
    )
}

impl Reader {
    pub(super) fn exported_axioms(
        &mut self,
        object: &Obj,
        entries_left: &mut usize,
    ) -> Result<ExportedAxiomsEntry, DecodeError> {
        constructor(object, 0, format::PROD_POINTERS)?;
        let listed = field(object, format::PROD_SND)?;
        let size = array_length(&listed)?;
        *entries_left = entries_left
            .checked_sub(size)
            .ok_or_else(|| limit("exported axiom cells"))?;
        Ok(ExportedAxiomsEntry {
            declaration: self.name(&field(object, format::PROD_FST)?)?,
            axioms: (0..size)
                .map(|index| self.name(&listed.array_child(index)))
                .collect::<Result<_, _>>()?,
        })
    }
}
