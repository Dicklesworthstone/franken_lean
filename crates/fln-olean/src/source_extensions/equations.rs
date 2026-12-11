//! Decode the sparse option array written by Lean.Meta.saveEqnAffectingOptions.
use super::*;
use fln_core::options::EquationOptions;

pub const EQUATION_OPTIONS_EXTENSION: &str = "Lean.Meta.eqnOptionsExt";

impl Reader {
    pub(super) fn equation_options(
        &mut self,
        obj: &Obj,
    ) -> Result<(Name, EquationOptions), DecodeError> {
        constructor(obj, 0, format::PROD_POINTERS)?;
        let declaration = self.name(&field(obj, format::PROD_FST)?)?;
        let values = field(obj, format::PROD_SND)?;
        let size = array_length(&values)?;
        let defaults = EquationOptions::default().entries();
        if size == 0 || size > defaults.len() {
            return Err(shape("invalid equation option count"));
        }
        let mut available = defaults.into_iter().enumerate();
        let mut options = defaults.map(|(_, default)| default);
        for i in 0..size {
            let pair = values.array_child(i);
            constructor(&pair, 0, format::PROD_POINTERS)?;
            let key = self.name(&field(&pair, format::PROD_FST)?)?;
            let Some((index, (_, default))) =
                available.find(|(_, (name, _))| key == Name::from_components(name.split('.')))
            else {
                return Err(shape("unknown, repeated or unordered equation option"));
            };
            let value = field(&pair, format::PROD_SND)?;
            constructor(&value, 1, 0)?; // DataValue.ofBool
            let byte = value
                .try_ctor_scalar_u64(0)
                .ok_or_else(|| shape("missing equation option Boolean"))?
                as u8;
            if byte != u8::from(!default) {
                return Err(shape("invalid or default-valued equation option"));
            }
            options[index] = !default;
        }
        let [nonrecursive, deep_recursive_split, use_backward] = options;
        Ok((
            declaration,
            EquationOptions {
                nonrecursive,
                deep_recursive_split,
                use_backward,
            },
        ))
    }
}
