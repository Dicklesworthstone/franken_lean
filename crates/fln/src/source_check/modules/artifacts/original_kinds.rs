//! Preserve original declaration kinds behind checked public Axiom interfaces.
use super::*;

/// The pin retains a hidden declaration's actual kind when its public logical
/// interface is an Axiom. Compiler signatures alone cannot distinguish such an
/// imported definition from a genuinely noncomputable axiom.
pub(super) fn capture(
    public: &mut ArtifactData,
    private: &mut ArtifactData,
    meter: &mut Meter,
) -> Result<(), SourceModuleCheckError> {
    use fln_olean::source_extensions::{OriginalConstKind, OriginalConstKindEntry};

    meter.work(
        private
            .constants
            .len()
            .saturating_add(public.constants.len()),
    )?;
    let private_constants: BTreeMap<_, _> = private
        .constants
        .iter()
        .map(|constant| (constant.name(), constant))
        .collect();
    let mut rows = Vec::new();
    for constant in &public.constants {
        let ConstantInfo::Axiom(signature) = constant else {
            continue;
        };
        let Some(implementation) = private_constants.get(&signature.base.name) else {
            return Err(SourceModuleCheckError::Replay {
                module: public.name.clone(),
                error: Box::new(EngineExecutionError::NotImplemented {
                    feature: "a public source interface without its owned private declaration",
                }),
            });
        };
        if implementation.constant_val() != &signature.base {
            return Err(SourceModuleCheckError::Replay {
                module: public.name.clone(),
                error: Box::new(EngineExecutionError::NotImplemented {
                    feature: "source original-kind metadata with different public and private headers",
                }),
            });
        }
        let kind = match implementation {
            ConstantInfo::Axiom(_) => continue,
            ConstantInfo::Defn(_) => OriginalConstKind::Defn,
            ConstantInfo::Thm(_) => OriginalConstKind::Thm,
            ConstantInfo::Opaque(_) => OriginalConstKind::Opaque,
            _ => {
                return Err(SourceModuleCheckError::Replay {
                    module: public.name.clone(),
                    error: Box::new(EngineExecutionError::NotImplemented {
                        feature: "unsupported erased source declaration kind",
                    }),
                });
            }
        };
        meter.work(1)?;
        meter.bytes(
            signature
                .base
                .name
                .to_canonical_bytes()
                .len()
                .saturating_mul(2),
        )?;
        rows.push(OriginalConstKindEntry {
            declaration: signature.base.name.clone(),
            kind,
        });
    }
    rows.sort_by(|left, right| left.declaration.quick_cmp(&right.declaration));
    public.metadata.original_const_kinds = rows.clone();
    private.metadata.original_const_kinds = rows;
    Ok(())
}

#[cfg(test)]
#[path = "original_kinds_tests.rs"]
mod tests;
