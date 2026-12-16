//! Shared delta policy for unification, source reduction and coercion hints.
//! The order is the pin's transparency order (Lean/Meta/GetUnfoldableConst.lean).
use crate::reducibility::{self, Reducibility, ReducibilityError};
use fln_core::name::Name;
use fln_env::constants::ReducibilityHints;
use fln_env::environment::Environment;

/// Opaque, unsafe and partial definitions are ineligible at every mode.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum UnificationTransparency {
    None,
    Abbreviations,
    /// Instance search admits reducible and instance-reducible definitions.
    Instances,
    /// Implicit argument comparisons also admit implicit-reducible definitions.
    Implicit,
    /// Ordinary term conversion admits all but irreducible definitions.
    Default,
    /// Unfold every safe definition, including explicitly irreducible ones.
    SafeDefinitions,
}

impl UnificationTransparency {
    /// The two intermediate modes also support reducing semireducible class
    /// projections by exposing the constructor of their receiver.
    pub(crate) fn projects_instances(self) -> bool {
        matches!(self, Self::Instances | Self::Implicit)
    }

    /// The caller checks definition safety and the universe arity. A kernel
    /// abbreviation hint is a fallback only when no source status is known.
    pub(crate) fn can_unfold(
        self,
        env: &Environment,
        name: &Name,
        hints: ReducibilityHints,
    ) -> Result<bool, ReducibilityError> {
        match self {
            Self::None => Ok(false),
            Self::SafeDefinitions => Ok(true),
            _ => Ok(self.permits(reducibility::table(env)?.get(name), hints)),
        }
    }

    fn permits(self, status: Option<Reducibility>, hints: ReducibilityHints) -> bool {
        let status = status.unwrap_or(if hints == ReducibilityHints::Abbrev {
            Reducibility::Reducible
        } else {
            Reducibility::Semireducible
        });
        match self {
            Self::None => false,
            Self::Abbreviations => status == Reducibility::Reducible,
            Self::Instances => status.unfolds_at_instances(),
            Self::Implicit => {
                status.unfolds_at_instances() || status == Reducibility::ImplicitReducible
            }
            Self::Default => status != Reducibility::Irreducible,
            Self::SafeDefinitions => true,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_status_opens_at_its_own_threshold_even_on_an_abbreviation() {
        use Reducibility::*;
        use UnificationTransparency::*;
        for (mode, expected) in [
            (None, [false, false, false, false, false]),
            (Abbreviations, [true, false, false, false, false]),
            (Instances, [true, true, false, false, false]),
            (Implicit, [true, true, true, false, false]),
            (Default, [true, true, true, true, false]),
            (SafeDefinitions, [true, true, true, true, true]),
        ] {
            let statuses = [
                Reducible,
                InstanceReducible,
                ImplicitReducible,
                Semireducible,
                Irreducible,
            ];
            for hint in [ReducibilityHints::Abbrev, ReducibilityHints::Regular(1)] {
                assert_eq!(
                    statuses.map(|status| mode.permits(Some(status), hint)),
                    expected,
                    "{mode:?} with {hint:?}"
                );
            }
            assert_eq!(
                mode.permits(Option::None, ReducibilityHints::Abbrev),
                expected[0]
            );
            assert_eq!(
                mode.permits(Option::None, ReducibilityHints::Regular(1)),
                expected[3]
            );
        }
    }
}
