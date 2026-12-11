//! Bounds contributed by the pinned omega tactic when it first encounters an atom.
use super::*;

impl Normalization {
    pub(super) fn record_atom_bounds(&mut self, atom: &Expr) -> Result<(), NatDefinitionElabError> {
        let Some((head, args)) = named_application(atom) else {
            return Ok(());
        };
        match args.as_slice() {
            [domain, instance, left, right] if named_constant(domain, "Int") => {
                let (lemmas, minimum) = if head == Name::from_components(["Min", "min"])
                    && named_constant(instance, "Int.instMin")
                {
                    (["Int.min_le_left", "Int.min_le_right"], true)
                } else if head == Name::from_components(["Max", "max"])
                    && named_constant(instance, "Int.instMax")
                {
                    (["Int.le_max_left", "Int.le_max_right"], false)
                } else {
                    return Ok(());
                };
                for (lemma, operand) in lemmas.into_iter().zip([left, right]) {
                    let proof = apply(constant(lemma), [left.clone(), right.clone()]);
                    if minimum {
                        self.record_le(atom, operand, proof)?;
                    } else {
                        self.record_le(operand, atom, proof)?;
                    }
                }
            }
            [natural] if head == Name::from_components(["Int", "ofNat"]) => {
                if let Some(value) = super::super::unary(natural, "Int.natAbs") {
                    let negative = apply(constant("Int.neg"), [value.clone()]);
                    self.record_le(
                        &value,
                        atom,
                        apply(constant("Int.le_natAbs"), [value.clone()]),
                    )?;
                    self.record_le(
                        &negative,
                        atom,
                        apply(constant("Lean.Omega.Int.neg_le_natAbs"), [value]),
                    )?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn record_le(
        &mut self,
        lower: &Expr,
        upper: &Expr,
        proof: Expr,
    ) -> Result<(), NatDefinitionElabError> {
        let rows = self.pending_facts.len().saturating_add(1);
        if rows > self.limits.max_rows {
            return Err(resource(OmegaResource::Rows, self.limits.max_rows, rows));
        }
        self.pending_facts
            .try_reserve(1)
            .map_err(|_| resource(OmegaResource::Allocation, 0, 1))?;
        self.pending_facts.push((
            standard_sub("Int", upper.clone(), lower.clone()),
            apply(
                constant("Int.sub_nonneg_of_le"),
                [upper.clone(), lower.clone(), proof],
            ),
        ));
        Ok(())
    }
}
