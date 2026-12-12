//! Decode `Lean.Meta.Match.Extension.extension` entries (vendored
//! `src/Lean/Meta/Match/MatcherInfo.lean:16-148`, `stage0/stdlib/Lean/Meta/Match/MatcherInfo.c`).
use super::*;

pub const MATCHER_INFO_EXTENSION: &str = "Lean.Meta.Match.Extension.extension";

/// One alternative's parameter shape (`Lean.Meta.Match.AltParamInfo`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MatcherAltParamInfo {
    pub num_fields: u32,
    pub num_overlaps: u32,
    pub has_unit_thunk: bool,
}

/// One matcher declaration's metadata (`Lean.Meta.Match.Extension.Entry`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MatcherInfoEntry {
    pub matcher: Name,
    pub num_params: u32,
    pub num_discrs: u32,
    pub alt_infos: Vec<MatcherAltParamInfo>,
    pub u_elim_pos: Option<u32>,
    pub discr_h_names: Vec<Option<Name>>,
}

impl Reader {
    fn optional_nat(obj: &Obj) -> Result<Option<u32>, DecodeError> {
        if obj.is_scalar() {
            return if obj.unbox() == 0 {
                Ok(None)
            } else {
                Err(shape("unknown field-less Option Nat"))
            };
        }
        constructor(obj, 1, 1)?;
        Ok(Some(natural(&field(obj, 0)?)?))
    }

    fn optional_discr_name(&mut self, obj: &Obj) -> Result<Option<Name>, DecodeError> {
        // `DiscrInfo` is a one-field structure over `Option Name`, unboxed directly to
        // `Option Name` in Lean's compiled representation (`MatcherInfo.c:4890`).
        if obj.is_scalar() {
            return if obj.unbox() == 0 {
                Ok(None)
            } else {
                Err(shape("unknown field-less DiscrInfo"))
            };
        }
        constructor(obj, 1, 1)?;
        Ok(Some(self.name(&field(obj, 0)?)?))
    }

    pub(super) fn matcher_info(&mut self, obj: &Obj) -> Result<MatcherInfoEntry, DecodeError> {
        // `Extension.Entry` (`ctor(0, 2, 0)`): `name`, `info`.
        constructor(obj, 0, 2)?;
        let matcher = self.name(&field(obj, 0)?)?;
        let info = field(obj, 1)?;
        // `MatcherInfo` (`ctor(0, 6, 0)`): `numParams`, `numDiscrs`, `altInfos`, `uElimPos?`,
        // `discrInfos`, `overlaps`.
        constructor(&info, 0, 6)?;
        let num_params = natural(&field(&info, 0)?)?;
        let num_discrs = natural(&field(&info, 1)?)?;

        let alt_infos_obj = field(&info, 2)?;
        let alt_count = array_length(&alt_infos_obj)?;
        self.indices_left = self
            .indices_left
            .checked_sub(alt_count)
            .ok_or_else(|| limit("matcher alternative cells"))?;
        let mut alt_infos = Vec::with_capacity(alt_count);
        for i in 0..alt_count {
            let alt = alt_infos_obj.array_child(i);
            // `AltParamInfo` (`ctor(0, 2, 1)`): `numFields`, `numOverlaps`, scalar `hasUnitThunk`.
            constructor(&alt, 0, 2)?;
            let num_fields = natural(&field(&alt, 0)?)?;
            let num_overlaps = natural(&field(&alt, 1)?)?;
            let unit_byte = alt
                .try_ctor_scalar_u64(2 * 8)
                .ok_or_else(|| shape("missing AltParamInfo hasUnitThunk"))?
                as u8;
            let has_unit_thunk = match unit_byte {
                0 => false,
                1 => true,
                _ => return Err(shape("invalid AltParamInfo hasUnitThunk")),
            };
            alt_infos.push(MatcherAltParamInfo {
                num_fields,
                num_overlaps,
                has_unit_thunk,
            });
        }

        let u_elim_pos = Self::optional_nat(&field(&info, 3)?)?;

        let discr_infos_obj = field(&info, 4)?;
        let discr_count = array_length(&discr_infos_obj)?;
        self.indices_left = self
            .indices_left
            .checked_sub(discr_count)
            .ok_or_else(|| limit("matcher discriminant cells"))?;
        let mut discr_h_names = Vec::with_capacity(discr_count);
        for i in 0..discr_count {
            discr_h_names.push(self.optional_discr_name(&discr_infos_obj.array_child(i))?);
        }

        Ok(MatcherInfoEntry {
            matcher,
            num_params,
            num_discrs,
            alt_infos,
            u_elim_pos,
            discr_h_names,
        })
    }
}
