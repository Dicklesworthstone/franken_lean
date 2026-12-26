//! Declarations both admission seats accepted in a snapshot, to be published in a later
//! environment of the same line.
//!
//! The rule is weakening. If the kernel and the checker accept a declaration in an environment,
//! they accept it in every environment that adds constants to it, as long as neither had looked
//! for one of the added names in vain: every constant they did read is still the same, and every
//! name they found missing still is. The snapshot is therefore an observed environment
//! ([`fln_env::observation`]), and [`SnapshotAdmissions`] publishes a declaration only where the
//! record still holds. Anywhere else the caller has the declaration checked again.
//!
//! Only an admission creates a [`SnapshotAdmissions`], so there is no way to hand one a verdict.
use crate::{Admitted, CheckerAgreement, EngineAdmissionLimits};
use fln_core::name::Name;
use fln_core::options::KVMap;
use fln_core::outcome::Outcome;
use fln_env::environment::{Environment, EnvironmentEntry};
use fln_env::observation::Observations;
use fln_kernel::Declaration;
use std::sync::Arc;

struct Accepted {
    declaration: Declaration,
    entry: EnvironmentEntry,
    checker: CheckerAgreement,
}

impl Accepted {
    fn name(&self) -> &Name {
        self.entry.declaration().name()
    }
}

/// A sequence of definitions and theorems, each accepted by both seats in the snapshot extended by
/// those before it.
pub struct SnapshotAdmissions {
    snapshot: Environment,
    observations: Arc<Observations>,
    options: KVMap,
    limits: EngineAdmissionLimits,
    accepted: Vec<Accepted>,
}

impl SnapshotAdmissions {
    /// Have both seats check `declarations` in order. `None` unless they accept every one, and for
    /// a declaration that is not a single definition or theorem: the caller then admits them in
    /// the ordinary way, which gives the verdict and its error.
    pub fn check(
        engine: &Admitted,
        declarations: impl IntoIterator<Item = Declaration>,
        options: &KVMap,
        limits: EngineAdmissionLimits,
    ) -> Option<Self> {
        let (environment, observations) = engine.environment.observed();
        let mut current = engine.clone();
        current.environment = environment;
        let mut accepted = Vec::new();
        for declaration in declarations {
            let name = match &declaration {
                Declaration::Defn(value) => value.base.name.clone(),
                Declaration::Thm(value) => value.base.name.clone(),
                _ => return None,
            };
            let Ok(Outcome::Complete((successor, declaration, checker))) =
                current.admit_source(declaration, options, limits)
            else {
                return None;
            };
            accepted.push(Accepted {
                declaration,
                entry: successor.environment.entry(&name)?,
                checker,
            });
            current = successor;
        }
        Some(Self {
            snapshot: engine.environment.clone(),
            observations,
            options: options.clone(),
            limits,
            accepted,
        })
    }

    /// `engine` with `declaration` published, if this record says that both seats accept it there.
    pub(crate) fn publish(
        &self,
        engine: &Admitted,
        declaration: &Declaration,
        options: &KVMap,
        limits: EngineAdmissionLimits,
    ) -> Option<(Admitted, CheckerAgreement)> {
        if limits != self.limits || *options != self.options {
            return None;
        }
        let index = self
            .accepted
            .iter()
            .position(|accepted| accepted.declaration == *declaration)?;
        let (earlier, rest) = self.accepted.split_at(index);
        let accepted = rest.first()?;
        // Checked after its predecessors, so it may use them: they must be here, unchanged.
        if !earlier.iter().all(|before| {
            engine.environment.decl_digest(before.name()) == Some(before.entry.digest())
        }) {
            return None;
        }
        let own = |name: &Name| earlier.iter().any(|before| before.name() == name);
        if !engine
            .environment
            .answers_apart_from(&self.snapshot, &self.observations, own)
        {
            return None;
        }
        let mut successor = engine.clone();
        successor.environment = engine.environment.with_entry(accepted.entry.clone()).ok()?;
        Some((successor, accepted.checker))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_core::expr::Expr;
    use fln_core::level::Level;
    use fln_env::constants::{AxiomVal, ConstantInfo, ConstantVal, TheoremVal};
    use fln_kernel::verdict::Budget;

    fn n(text: &str) -> Name {
        Name::from_components(text.split('.'))
    }

    fn axiom(name: &str, type_: Expr) -> ConstantInfo {
        ConstantInfo::Axiom(AxiomVal {
            base: ConstantVal {
                name: n(name),
                level_params: Vec::new(),
                type_,
            },
            is_unsafe: false,
        })
    }

    fn prop() -> Expr {
        Expr::sort(Level::zero())
    }

    fn constant(name: &str) -> Expr {
        Expr::const_(n(name), Vec::new())
    }

    fn theorem(name: &str, type_: Expr, value: Expr) -> Declaration {
        Declaration::Thm(TheoremVal {
            base: ConstantVal {
                name: n(name),
                level_params: Vec::new(),
                type_,
            },
            value,
            all: vec![n(name)],
        })
    }

    /// `P : Prop` and `p : P`.
    fn world() -> Admitted {
        let environment = Environment::new()
            .add_decl(axiom("P", prop()))
            .unwrap()
            .add_decl(axiom("p", constant("P")))
            .unwrap();
        Admitted {
            environment,
            checker_environment: None,
            imported_modules: Arc::default(),
            imported_environment: None,
            imported_module_dependencies: Arc::default(),
            executable_opaques: Arc::default(),
            runtime_initializers: Arc::default(),
            options: KVMap::new(),
        }
    }

    fn limits() -> EngineAdmissionLimits {
        EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024))
    }

    fn check(engine: &Admitted, declarations: &[Declaration]) -> Option<SnapshotAdmissions> {
        SnapshotAdmissions::check(
            engine,
            declarations.iter().cloned(),
            &KVMap::new(),
            limits(),
        )
    }

    fn publish(
        record: &SnapshotAdmissions,
        engine: &Admitted,
        declaration: &Declaration,
    ) -> Option<Admitted> {
        record
            .publish(engine, declaration, &KVMap::new(), limits())
            .map(|(engine, _)| engine)
    }

    fn declare(engine: &Admitted, info: ConstantInfo) -> Admitted {
        let mut later = engine.clone();
        later.environment = engine.environment.add_decl(info).unwrap();
        later
    }

    #[test]
    fn a_published_admission_is_the_admission_the_seats_would_give() {
        let engine = world();
        let first = theorem("first", constant("P"), constant("p"));
        let second = theorem("second", constant("P"), constant("first"));
        let record = check(&engine, &[first.clone(), second.clone()]).unwrap();
        // Other declarations arrived in the meantime.
        let mut published = declare(&engine, axiom("other", prop()));
        let mut admitted = published.clone();
        for declaration in [first, second] {
            published = record
                .publish(&published, &declaration, &KVMap::new(), limits())
                .unwrap()
                .0;
            let Ok(Outcome::Complete((next, _, _))) =
                admitted.admit_source(declaration, &KVMap::new(), limits())
            else {
                panic!("both seats accept it");
            };
            admitted = next;
            assert_eq!(published.environment, admitted.environment);
            assert_eq!(
                published.logical_root(&KVMap::new()),
                admitted.logical_root(&KVMap::new())
            );
        }
    }

    #[test]
    fn only_what_both_seats_accept_is_recorded() {
        let engine = world();
        let wrong = theorem("wrong", constant("P"), prop());
        assert!(check(&engine, std::slice::from_ref(&wrong)).is_none());
        let right = theorem("right", constant("P"), constant("p"));
        assert!(check(&engine, &[right.clone(), wrong]).is_none());
        // A name taken in the snapshot, and one taken by a declaration of the same sequence.
        let again = theorem("p", constant("P"), constant("p"));
        assert!(check(&engine, &[again]).is_none());
        assert!(check(&engine, &[right.clone(), right]).is_none());
        // An axiom has nothing to check in advance.
        let axiom = Declaration::Axiom(AxiomVal {
            base: ConstantVal {
                name: n("extra"),
                level_params: Vec::new(),
                type_: prop(),
            },
            is_unsafe: false,
        });
        assert!(check(&engine, &[axiom]).is_none());
    }

    #[test]
    fn a_declaration_that_was_not_checked_is_not_published() {
        let engine = world();
        let record = check(&engine, &[theorem("t", constant("P"), constant("p"))]).unwrap();
        for unchecked in [
            theorem("u", constant("P"), constant("p")),
            theorem("t", constant("P"), prop()),
            theorem("t", prop(), constant("p")),
        ] {
            assert!(publish(&record, &engine, &unchecked).is_none());
        }
    }

    #[test]
    fn a_taken_name_or_a_name_found_missing_stops_publication() {
        let engine = world();
        let checked = theorem("t", constant("P"), constant("p"));
        let record = check(&engine, std::slice::from_ref(&checked)).unwrap();
        assert!(publish(&record, &engine, &checked).is_some());
        let taken = declare(&engine, axiom("t", prop()));
        assert!(publish(&record, &taken, &checked).is_none());
        // Whatever name the seats looked for in vain. The record says which ones.
        let missing = n("Nat");
        record.observations.absent_for_test(&missing);
        let later = declare(&engine, axiom("Nat", prop()));
        assert!(publish(&record, &later, &checked).is_none());
    }

    #[test]
    fn a_predecessor_must_be_there_unchanged() {
        let engine = world();
        let first = theorem("first", constant("P"), constant("p"));
        let second = theorem("second", constant("P"), constant("first"));
        let record = check(&engine, &[first, second.clone()]).unwrap();
        assert!(publish(&record, &engine, &second).is_none());
        let replaced = declare(&engine, axiom("first", constant("P")));
        assert!(publish(&record, &replaced, &second).is_none());
    }

    #[test]
    fn another_line_or_other_limits_or_options_are_checked_again() {
        let engine = world();
        let checked = theorem("t", constant("P"), constant("p"));
        let record = check(&engine, std::slice::from_ref(&checked)).unwrap();
        // Equal contents, but not derived from the snapshot.
        assert!(publish(&record, &world(), &checked).is_none());
        let mut other = limits();
        other.kernel = Budget::for_stack_bytes(4 * 1024 * 1024);
        assert!(
            record
                .publish(&engine, &checked, &KVMap::new(), other)
                .is_none()
        );
        let mut options = KVMap::new();
        options.insert(
            n("debug.skipKernelTC"),
            fln_core::options::DataValue::OfBool(true),
        );
        assert!(
            record
                .publish(&engine, &checked, &options, limits())
                .is_none()
        );
    }
}
