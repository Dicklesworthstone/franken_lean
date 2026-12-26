//! Declarations both admission seats accepted in a snapshot, to be published in a later
//! environment.
//!
//! The rule is weakening. If the kernel and the checker accept a declaration in an environment,
//! they accept it in every environment that has the same constants and more, as long as neither
//! had looked for one of the added names in vain: every constant they did read is still the same,
//! and every name they found missing still is. The snapshot is therefore an observed environment
//! ([`fln_env::observation`]), and a declaration is published only where the record still holds.
//! Anywhere else the caller has the declaration checked again.
//!
//! The snapshot may belong to a draft of the file ([`fln_env::environment::draft`]), in which a
//! theorem can lack its proof. Both seats then took the statement of that theorem for granted, so
//! the record only holds where the theorem has been admitted with the same statement, and only if
//! neither seat asked for its proof. [`Correspondence`] sees to both.
//!
//! Only an admission creates a [`SnapshotAdmission`], so there is no way to hand one a verdict.
use crate::{Admitted, CheckerAgreement, EngineAdmissionLimits};
use fln_core::options::KVMap;
use fln_core::outcome::Outcome;
use fln_env::environment::draft::Correspondence;
use fln_env::environment::{Environment, EnvironmentEntry};
use fln_env::observation::Observations;
use fln_kernel::Declaration;
use std::sync::Arc;

/// A declaration of one constant that both seats accepted in a snapshot.
pub struct SnapshotAdmission {
    snapshot: Environment,
    observations: Arc<Observations>,
    options: KVMap,
    limits: EngineAdmissionLimits,
    declaration: Declaration,
    entry: EnvironmentEntry,
    checker: CheckerAgreement,
}

/// Admissions, and how the environment they were made in relates to the one at hand.
#[derive(Clone, Copy)]
pub struct CheckedBefore<'a> {
    pub admissions: &'a [SnapshotAdmission],
    pub both: &'a Correspondence,
}

impl SnapshotAdmission {
    /// Have both seats check `declaration`. `None` unless they accept it, and for one that is not
    /// of a single axiom, definition or theorem: the caller then admits it in the ordinary way,
    /// which gives the verdict and its error.
    pub fn check(
        engine: &Admitted,
        declaration: Declaration,
        options: &KVMap,
        limits: EngineAdmissionLimits,
    ) -> Option<Self> {
        let name = match &declaration {
            Declaration::Defn(value) => value.base.name.clone(),
            Declaration::Thm(value) => value.base.name.clone(),
            Declaration::Axiom(value) => value.base.name.clone(),
            _ => return None,
        };
        let (environment, observations) = engine.environment.observed();
        let mut observed = engine.clone();
        observed.environment = environment;
        let Ok(Outcome::Complete((successor, declaration, checker))) =
            observed.admit_source(declaration, options, limits)
        else {
            return None;
        };
        Some(Self {
            snapshot: engine.environment.clone(),
            observations,
            options: options.clone(),
            limits,
            declaration,
            entry: successor.environment.entry(&name)?,
            checker,
        })
    }
}

impl CheckedBefore<'_> {
    /// `engine` with `declaration` published, if one of the admissions says that both seats accept
    /// it there.
    pub(crate) fn publish(
        &self,
        engine: &Admitted,
        declaration: &Declaration,
        options: &KVMap,
        limits: EngineAdmissionLimits,
    ) -> Option<(Admitted, CheckerAgreement)> {
        let Self { admissions, both } = self;
        let admission = admissions
            .iter()
            .find(|admission| *declaration == admission.declaration)?;
        if limits != admission.limits
            || *options != admission.options
            || !both.answers(
                &admission.snapshot,
                &engine.environment,
                &admission.observations,
            )
        {
            return None;
        }
        let mut successor = engine.clone();
        successor.environment = engine
            .environment
            .with_entry(admission.entry.clone())
            .ok()?;
        Some((successor, admission.checker))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_core::expr::{Expr, ExprNode};
    use fln_core::level::Level;
    use fln_core::name::Name;
    use fln_env::constants::{AxiomVal, ConstantInfo, ConstantVal, TheoremVal};
    use fln_kernel::verdict::Budget;

    fn n(text: &str) -> Name {
        Name::from_components(text.split('.'))
    }

    fn statement(name: &str, type_: Expr) -> ConstantVal {
        ConstantVal {
            name: n(name),
            level_params: Vec::new(),
            type_,
        }
    }

    fn axiom(name: &str, type_: Expr) -> ConstantInfo {
        ConstantInfo::Axiom(AxiomVal {
            base: statement(name, type_),
            is_unsafe: false,
        })
    }

    fn prop() -> Expr {
        Expr::sort(Level::zero())
    }

    fn constant(name: &str) -> Expr {
        Expr::const_(n(name), Vec::new())
    }

    fn theorem_value(name: &str, type_: Expr, value: Expr) -> TheoremVal {
        TheoremVal {
            base: statement(name, type_),
            value,
            all: vec![n(name)],
        }
    }

    fn theorem(name: &str, type_: Expr, value: Expr) -> Declaration {
        Declaration::Thm(theorem_value(name, type_, value))
    }

    fn empty() -> Admitted {
        Admitted {
            environment: Environment::new(),
            checker_environment: None,
            imported_modules: Arc::default(),
            imported_environment: None,
            imported_module_dependencies: Arc::default(),
            executable_opaques: Arc::default(),
            runtime_initializers: Arc::default(),
            options: KVMap::new(),
        }
    }

    fn declare(engine: &Admitted, info: ConstantInfo) -> Admitted {
        let mut later = engine.clone();
        later.environment = engine.environment.add_decl(info).unwrap();
        later
    }

    /// `P : Prop` and `p : P`.
    fn world() -> Admitted {
        let world = declare(&empty(), axiom("P", prop()));
        declare(&world, axiom("p", constant("P")))
    }

    fn stand_in(engine: &Admitted, name: &str, type_: Expr) -> Admitted {
        let mut draft = engine.clone();
        draft.environment = engine
            .environment
            .with_stand_in(statement(name, type_))
            .unwrap();
        draft
    }

    fn limits() -> EngineAdmissionLimits {
        EngineAdmissionLimits::new(Budget::for_stack_bytes(2 * 1024 * 1024))
    }

    fn check(engine: &Admitted, declaration: &Declaration) -> Option<SnapshotAdmission> {
        SnapshotAdmission::check(engine, declaration.clone(), &KVMap::new(), limits())
    }

    fn publish_beside(
        admission: &SnapshotAdmission,
        both: &Correspondence,
        engine: &Admitted,
        declaration: &Declaration,
    ) -> Option<Admitted> {
        let admissions = std::slice::from_ref(admission);
        CheckedBefore { admissions, both }
            .publish(engine, declaration, &KVMap::new(), limits())
            .map(|(engine, _)| engine)
    }

    /// Where `engine` comes from the snapshot itself.
    fn publish(
        admission: &SnapshotAdmission,
        engine: &Admitted,
        declaration: &Declaration,
    ) -> Option<Admitted> {
        let both = Correspondence::new(&admission.snapshot);
        publish_beside(admission, &both, engine, declaration)
    }

    fn admit(engine: &Admitted, declaration: Declaration) -> Admitted {
        let Ok(Outcome::Complete((next, _, _))) =
            engine.admit_source(declaration, &KVMap::new(), limits())
        else {
            panic!("both seats accept it");
        };
        next
    }

    #[test]
    fn a_published_admission_is_the_admission_the_seats_would_give() {
        let engine = world();
        let first = theorem("first", constant("P"), constant("p"));
        let record = check(&engine, &first).unwrap();
        // Other declarations arrived in the meantime.
        let later = declare(&engine, axiom("other", prop()));
        let published = publish(&record, &later, &first).unwrap();
        let admitted = admit(&later, first);
        assert_eq!(published.environment, admitted.environment);
        assert_eq!(
            published.logical_root(&KVMap::new()),
            admitted.logical_root(&KVMap::new())
        );
    }

    #[test]
    fn a_theorem_without_its_proof_is_enough_for_one_that_uses_it() {
        let start = world();
        let first = theorem("first", constant("P"), constant("p"));
        let second = theorem("second", constant("P"), constant("first"));
        let draft = stand_in(&start, "first", constant("P"));
        let record = check(&draft, &second).unwrap();
        let mut both = Correspondence::new(&start.environment);
        // The second theorem is not published before the first has been admitted.
        assert!(publish_beside(&record, &both, &start, &second).is_none());
        let real = admit(&declare(&start, axiom("aside", prop())), first);
        assert!(both.advance(&draft.environment, &real.environment));
        let published = publish_beside(&record, &both, &real, &second).unwrap();
        assert_eq!(published.environment, admit(&real, second).environment);
        assert!(!published.environment.has_assumptions());
    }

    #[test]
    fn a_theorem_with_another_statement_is_not_the_one_that_was_assumed() {
        let start = declare(&world(), axiom("Q", prop()));
        // The draft has misread the first theorem.
        let draft = stand_in(&start, "first", constant("Q"));
        let second = theorem("second", constant("Q"), constant("first"));
        let record = check(&draft, &second).unwrap();
        let real = admit(&start, theorem("first", constant("P"), constant("p")));
        let mut both = Correspondence::new(&start.environment);
        assert!(!both.advance(&draft.environment, &real.environment));
        assert!(publish_beside(&record, &both, &real, &second).is_none());
        assert!(check(&real, &second).is_none());
    }

    #[test]
    fn an_admission_that_asked_for_a_missing_proof_is_not_published() {
        let start = world();
        let draft = stand_in(&start, "first", constant("P"));
        let real = admit(&start, theorem("first", constant("P"), constant("p")));
        let mut both = Correspondence::new(&start.environment);
        assert!(both.advance(&draft.environment, &real.environment));
        let second = theorem("second", constant("P"), constant("first"));
        let record = check(&draft, &second).unwrap();
        assert!(publish_beside(&record, &both, &real, &second).is_some());
        // A seat that unfolds the first theorem looks for what stands in the place of its proof.
        let proof = match draft.environment.find(&n("first")) {
            Some(ConstantInfo::Thm(theorem)) => theorem.value.clone(),
            other => panic!("{other:?}"),
        };
        let ExprNode::Const { name, .. } = proof.node() else {
            panic!("{proof:?}")
        };
        record.observations.absent_for_test(name);
        assert!(publish_beside(&record, &both, &real, &second).is_none());
    }

    #[test]
    fn only_what_both_seats_accept_is_recorded() {
        let engine = world();
        assert!(check(&engine, &theorem("wrong", constant("P"), prop())).is_none());
        // A name that is taken.
        assert!(check(&engine, &theorem("p", constant("P"), constant("p"))).is_none());
        // Of an axiom that is its type.
        let axiom = |type_| {
            Declaration::Axiom(AxiomVal {
                base: statement("extra", type_),
                is_unsafe: false,
            })
        };
        assert!(check(&engine, &axiom(constant("p"))).is_none());
        let record = check(&engine, &axiom(constant("P"))).unwrap();
        assert!(publish(&record, &engine, &axiom(constant("P"))).is_some());
        assert!(publish(&record, &engine, &axiom(prop())).is_none());
    }

    #[test]
    fn a_declaration_that_was_not_checked_is_not_published() {
        let engine = world();
        let record = check(&engine, &theorem("t", constant("P"), constant("p"))).unwrap();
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
        let record = check(&engine, &checked).unwrap();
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
    fn what_the_snapshot_had_must_be_there_unchanged() {
        let engine = world();
        let first = theorem("first", constant("P"), constant("p"));
        let second = theorem("second", constant("P"), constant("first"));
        let both = Correspondence::new(&engine.environment);
        // Checked after the first theorem of the same command.
        let record = check(&admit(&engine, first.clone()), &second).unwrap();
        let publish = |engine: &Admitted| publish_beside(&record, &both, engine, &second);
        assert!(publish(&engine).is_none());
        assert!(publish(&declare(&engine, axiom("first", constant("P")))).is_none());
        // The same theorem, admitted once more.
        assert!(publish(&admit(&engine, first)).is_some());
    }

    #[test]
    fn another_line_or_other_limits_or_options_are_checked_again() {
        let engine = world();
        let checked = theorem("t", constant("P"), constant("p"));
        let record = check(&engine, &checked).unwrap();
        // Equal contents, but not derived from the snapshot.
        assert!(publish(&record, &world(), &checked).is_none());
        let both = Correspondence::new(&engine.environment);
        let before = CheckedBefore {
            admissions: std::slice::from_ref(&record),
            both: &both,
        };
        let mut other = limits();
        other.kernel = Budget::for_stack_bytes(4 * 1024 * 1024);
        assert!(
            before
                .publish(&engine, &checked, &KVMap::new(), other)
                .is_none()
        );
        let mut options = KVMap::new();
        options.insert(
            n("debug.skipKernelTC"),
            fln_core::options::DataValue::OfBool(true),
        );
        assert!(
            before
                .publish(&engine, &checked, &options, limits())
                .is_none()
        );
    }
}
