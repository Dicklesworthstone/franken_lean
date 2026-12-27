//! Environments that run ahead of the one a file is checked in.
//!
//! While the command loop checks a file, a *draft* of it goes ahead and elaborates little more
//! than the statements, so that workers can start on the proofs early. Its environment is a guess
//! at the real one and never replaces it: nobody has checked what it declares. A theorem whose
//! proof the draft does not know is there as a *stand-in*: it has its statement, and in the place
//! of its proof a constant that is never declared.
//!
//! [`Correspondence`] says when something computed in a draft is also true of the real
//! environment. It has read constants, journals, and names that were not there
//! ([`crate::observation`]). So it holds as well
//!
//! * if every constant of the draft is in the real environment and is the same there, or is a
//!   stand-in for a theorem with the same statement whose proof nobody asked for;
//! * if no name that was looked for in vain is declared there; and
//! * if the journals that were read have the same rows. The real ones can have more, about
//!   declarations that only the real environment has: whoever reads such a row learns something
//!   about that declaration, and so has to have looked for it ([`RowSubject`]).
//!
//! Whoever unfolds a stand-in next looks up the constant that stands for the proof, does not find
//! it, and thereby records that the proof was needed. A reader that only goes by the form of a
//! proof has to ask for it with [`Environment::proof_of`], which records the same. If the
//! environment is not observed, as when a table is built that others use later, there is no telling
//! who relies on the answer, and the draft is of no use from then on.
use super::{
    DeclLineageToken, EnvError, Environment, NamedDigest, RegisteredExtension, same_assumptions,
    same_base_layer, same_journal,
};
use crate::constants::{ConstantInfo, ConstantVal, TheoremVal};
use crate::extensions::ExtensionEntry;
use crate::observation::Observations;
use fln_core::expr::{Expr, ExprNode};
use fln_core::fast_map::{FastMap, FastSet};
use fln_core::level::Level;
use fln_core::name::{LeafView, Name};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

const UNKNOWN_PROOF: &str = "_unknown_proof";

/// What stands in the place of the proof of `theorem`: a constant with the universe parameters of
/// the theorem. So two uses of the theorem unfold to the same term only if the proof would.
fn unknown_proof(theorem: &ConstantVal) -> Expr {
    let name = Name::num(Name::str(theorem.name.clone(), UNKNOWN_PROOF), 0);
    let levels = theorem.level_params.iter().cloned().map(Level::param);
    Expr::const_(name, levels.collect())
}

pub(crate) fn is_unknown_proof(name: &Name) -> bool {
    matches!(name.leaf_view(), LeafView::Num(0))
        && name
            .parent_ref()
            .is_some_and(|parent| matches!(parent.leaf_view(), LeafView::Str(UNKNOWN_PROOF)))
}

/// The theorem `statement` without its proof. No seat accepts it, for nothing is ever declared
/// under the name in the place of the proof.
pub fn stand_in(statement: ConstantVal) -> TheoremVal {
    TheoremVal {
        value: unknown_proof(&statement),
        all: vec![statement.name.clone()],
        base: statement,
    }
}

/// Whether `theorem` is what [`stand_in`] gives.
pub fn is_stand_in(theorem: &TheoremVal) -> bool {
    matches!(theorem.value.node(), ExprNode::Const { name, .. } if is_unknown_proof(name))
}

/// Whether a reader that keeps no record has asked for one of the proofs that are not there. A
/// draft shares it with every world that its stand-ins have been copied to.
#[derive(Debug, Clone, Default)]
pub(super) struct Asked(Arc<AtomicBool>);

/// It says nothing about the constant itself.
impl PartialEq for Asked {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl DeclLineageToken {
    /// [`Self::advance`], where `name` may be a stand-in.
    pub(super) fn advance_by(&self, name: Name, stand_in: Option<Asked>) -> Self {
        let Some(new) = stand_in else {
            return self.advance(name);
        };
        let asked = match &self.0.stand_ins {
            Some(known) => {
                if !Arc::ptr_eq(&known.0, &new.0) {
                    // Readers only report to one draft, so the other one must not count on them.
                    new.0.store(true, Ordering::Release);
                }
                known.clone()
            }
            None => new,
        };
        self.advance_with(name, Some(asked), true)
    }
}

impl Environment {
    /// This environment with a stand-in for the theorem `statement`.
    pub fn with_stand_in(&self, statement: ConstantVal) -> Result<Environment, EnvError> {
        self.with_unchecked(ConstantInfo::Thm(stand_in(statement)))
    }

    /// This environment with the constant `info`, which nobody has checked. The result is a draft
    /// and counts as such wherever that matters ([`Self::has_assumptions`]).
    pub fn with_unchecked(&self, info: ConstantInfo) -> Result<Environment, EnvError> {
        let name = info.name().clone();
        if self.contains(&name) {
            return Err(EnvError::DuplicateDeclaration { name });
        }
        let named = NamedDigest::new(Self::decl_content_digest(&info));
        let merged = self.insert_base_merged_digest(name.clone(), named.clone());
        let mut draft = self.clone();
        let state = draft.state_mut();
        state.base_merged_digests = merged;
        state.digests = state.digests.insert(name.clone(), named);
        state.lineage = match &info {
            ConstantInfo::Thm(theorem) if is_stand_in(theorem) => state
                .lineage
                .advance_by(name.clone(), Some(Asked::default())),
            _ => {
                let stand_ins = state.lineage.0.stand_ins.clone();
                state.lineage.advance_with(name.clone(), stand_ins, true)
            }
        };
        state.constants = state.constants.insert(name, Arc::new(info));
        Ok(draft)
    }

    /// Whether there is something in this environment that nobody has checked.
    pub fn is_draft(&self) -> bool {
        self.lineage.0.is_draft
    }

    /// Whether there is a stand-in in this environment.
    pub(super) fn has_stand_ins(&self) -> bool {
        self.lineage.0.stand_ins.is_some()
    }

    /// A reader that keeps no record has looked for `name` in vain.
    pub(super) fn asked_without_record(&self, name: &Name) {
        if let Some(asked) = &self.lineage.0.stand_ins
            && is_unknown_proof(name)
        {
            asked.0.store(true, Ordering::Release);
        }
    }

    /// To tell the draft that `info` comes from when somebody asks a copy of it for the proof.
    pub(super) fn asked_of(&self, info: &ConstantInfo) -> Option<Asked> {
        match info {
            ConstantInfo::Thm(theorem) if is_stand_in(theorem) => self.lineage.0.stand_ins.clone(),
            _ => None,
        }
    }

    /// Whether anybody can have learned from this draft that a proof is not there without having
    /// recorded it.
    fn has_untold_readers(&self) -> bool {
        self.lineage
            .0
            .stand_ins
            .as_ref()
            .is_some_and(|asked| asked.0.load(Ordering::Acquire))
    }

    /// The proof of `theorem`, for a reader that goes by its form.
    pub fn proof_of<'t>(&self, theorem: &'t TheoremVal) -> &'t Expr {
        if let ExprNode::Const { name, .. } = theorem.value.node()
            && is_unknown_proof(name)
        {
            match &self.observer {
                Some(observer) => observer.unknown_proof(),
                None => self.asked_without_record(name),
            }
        }
        &theorem.value
    }

    /// The stand-in `name`, if it is one.
    fn stand_in(&self, name: &Name) -> Option<&TheoremVal> {
        match self.constants.get(name)?.as_ref() {
            ConstantInfo::Thm(theorem) if is_stand_in(theorem) => Some(theorem),
            _ => None,
        }
    }

    /// Whether `name` is the same here as in `draft`, which has it.
    fn has_same_constant(&self, draft: &Self, name: &Name) -> bool {
        match draft.stand_in(name) {
            Some(stand_in) => matches!(
                self.constants.get(name).map(Arc::as_ref),
                Some(ConstantInfo::Thm(theorem))
                    if theorem.base == stand_in.base && !is_stand_in(theorem)
            ),
            None => match (
                self.digests.entries.get(name),
                draft.digests.entries.get(name),
            ) {
                (Some(here), Some(there)) => here.digest == there.digest,
                _ => false,
            },
        }
    }

    /// Whether the journal `name` has the same content here as in `other`.
    fn has_same_rows(&self, other: &Self, name: &Name) -> bool {
        let (here, there) = (self.extensions.get(name), other.extensions.get(name));
        same_journal(here, there)
            || matches!((here, there), (Some(here), Some(there))
                if here.state.descriptor == there.state.descriptor
                    && here.state.len() == there.state.len()
                    && here.state.content_digest() == there.state.content_digest())
    }

    /// Whether this environment has the declaration `name`, and `draft`, from the same start, does
    /// not.
    fn alone_has(&self, draft: &Self, name: &Name) -> bool {
        self.constants.contains_key(name) && !draft.constants.contains_key(name)
    }
}

/// The declaration that a row of `journal` is about, if that is all that anybody who reads the row
/// can learn something about.
pub type RowSubject = fn(journal: &Name, row: &ExtensionEntry) -> Option<Name>;

/// How far a draft and the real environment, which began as the same one, still say the same.
/// Whoever runs both brings it forward from one command to the next.
pub struct Correspondence {
    draft: Environment,
    real: Environment,
    /// What only the real environment has: theorems the draft left out, and what the elaboration
    /// of a proof declared on the side.
    extras: FastSet<Name>,
    subject: RowSubject,
    /// The journals of which the real one has had rows about `extras`: how many rows of the draft's
    /// and how many of the real one have been compared, unless they differed otherwise.
    apart: FastMap<Name, Option<(usize, usize)>>,
    /// What those rows are about.
    skipped: FastSet<Name>,
    bound: Option<Bound>,
    /// The journals that are bound on their own.
    bound_alone: FastMap<Name, Bound>,
    has_ended: bool,
}

/// The worlds that a draft and the real environment are bound to
/// ([`Environment::with_imported_metadata_validation`]), if these are not the same. Or those that
/// one journal of each is bound to ([`Environment::with_journal_validated_in`]).
struct Bound {
    then: Environment,
    now: Environment,
    /// Everything that only the real one has.
    extras: FastSet<Name>,
}

impl Bound {
    /// What `draft` and `real` are bound to, if all constants of the one are the same in the other
    /// and the same rows are validated in them.
    fn of(draft: &Environment, real: &Environment) -> Option<Self> {
        let then = draft.metadata_validation.as_deref()?;
        let now = real.metadata_validation.as_deref()?;
        let rows = |world: &Environment, journal: &Name| {
            let journal = world.extensions.get(journal);
            journal.map_or(0, |journal| journal.state.len())
        };
        let same_rows = real.extensions.iter().all(|(journal, _)| {
            rows(real, journal) + rows(then, journal) == rows(draft, journal) + rows(now, journal)
        });
        same_rows.then(|| Self::to(then, now)).flatten()
    }

    /// The same for one journal of the two.
    fn alone(draft: &RegisteredExtension, real: &RegisteredExtension) -> Option<Self> {
        let then = draft.validation.as_deref()?;
        let now = real.validation.as_deref()?;
        let same_rows = real.state.len() + then.rows.len() == draft.state.len() + now.rows.len();
        same_rows
            .then(|| Self::to(&then.world, &now.world))
            .flatten()
    }

    fn to(then: &Environment, now: &Environment) -> Option<Self> {
        // Both have come from the same imports, and share these.
        let mut own = then.constants.changed_since(&now.constants, Arc::ptr_eq);
        (same_base_layer(&then.base_layer, &now.base_layer)
            && same_assumptions(&then.assumptions, &now.assumptions)
            && own.all(|(name, _)| now.has_same_constant(then, name)))
        .then(|| {
            let extras = now.constants.added_since(&then.constants);
            Self {
                then: then.clone(),
                now: now.clone(),
                extras: extras.map(|(name, _)| name.clone()).collect(),
            }
        })
    }

    /// Whether the real one gives the same answers to all that anybody has asked of the draft's.
    fn answers(&self) -> bool {
        match &self.then.observer {
            Some(asked) => {
                !asked.needs_unknown_proof()
                    && !asked.any_was_absent_of(&self.extras)
                    && (self.extras.is_empty() || asked.allows_additions())
                    && asked.journals_hold(&|journal| {
                        journal.is_some_and(|journal| self.now.has_same_rows(&self.then, journal))
                    })
            }
            None => self.extras.is_empty(),
        }
    }
}

impl Correspondence {
    /// The draft and the real environment are both `start`.
    pub fn new(start: &Environment) -> Self {
        Self::with_subjects(start, |_, _| None)
    }

    /// The same, where `subject` knows some of the journals.
    pub fn with_subjects(start: &Environment, subject: RowSubject) -> Self {
        Self {
            draft: start.clone(),
            real: start.clone(),
            extras: FastSet::default(),
            subject,
            apart: FastMap::default(),
            skipped: FastSet::default(),
            bound: None,
            bound_alone: FastMap::default(),
            has_ended: false,
        }
    }

    /// The same commands have led to `draft` and to `real`. Whether the draft can still be used:
    /// once it has something that the real environment does not have, it cannot.
    pub fn advance(&mut self, draft: &Environment, real: &Environment) -> bool {
        if !self.has_ended {
            self.has_ended = !self.follow(draft, real);
            self.draft = draft.clone();
            self.real = real.clone();
        }
        !self.has_ended
    }

    fn follow(&mut self, draft: &Environment, real: &Environment) -> bool {
        if !has_declarations_of(draft, &self.draft)
            || !has_declarations_of(real, &self.real)
            || draft.has_untold_readers()
        {
            return false;
        }
        if !draft.has_same_metadata_validation(&self.draft)
            || !real.has_same_metadata_validation(&self.real)
        {
            // The commands have bound the worlds that importers see to other ones.
            self.bound = Bound::of(draft, real);
            if self.bound.is_none() {
                return false;
            }
        }
        if !self.follow_bound_journals(draft, real) {
            return false;
        }
        self.extras
            .extend(real.names_added_since(&self.real).into_iter().cloned());
        draft
            .names_added_since(&self.draft)
            .into_iter()
            .all(|name| {
                self.extras.remove(name)
                    && !self.skipped.contains(name)
                    && real.has_same_constant(draft, name)
            })
            && {
                self.compare_rows(draft, real);
                true
            }
    }

    /// Go on to the worlds that single journals have been bound to in this step.
    fn follow_bound_journals(&mut self, draft: &Environment, real: &Environment) -> bool {
        if draft.same_extension_maps(&self.draft) && real.same_extension_maps(&self.real) {
            return true;
        }
        for (name, now) in real.extensions.iter() {
            let Some(then) = draft.extensions.get(name) else {
                continue;
            };
            if is_bound_as_in(then, &self.draft, name) && is_bound_as_in(now, &self.real, name) {
                continue;
            }
            if then.validation.is_none() && now.validation.is_none() {
                self.bound_alone.remove(name);
            } else if let Some(bound) = Bound::alone(then, now) {
                self.bound_alone.insert(name.clone(), bound);
            } else {
                return false;
            }
        }
        true
    }

    /// Compare the rows that both have got in this step.
    fn compare_rows(&mut self, draft: &Environment, real: &Environment) {
        if draft.same_extension_maps(&self.draft) && real.same_extension_maps(&self.real) {
            return;
        }
        for (name, journal) in real.extensions.iter() {
            if same_journal(Some(journal), self.real.extensions.get(name))
                && same_journal(draft.extensions.get(name), self.draft.extensions.get(name))
                || !self.apart.contains_key(name) && real.has_same_rows(draft, name)
            {
                continue;
            }
            let mut skipped = Vec::new();
            let compared = self.rows_after_the_last_step(name, draft, real, &mut skipped);
            self.apart.insert(name.clone(), compared);
            self.skipped.extend(skipped);
        }
    }

    /// How many rows of the journal `name` there are in `then` and in `now`, if they are the same
    /// but for those about declarations that only `now` has. Those are added to `skipped`.
    fn rows_after_the_last_step(
        &self,
        name: &Name,
        then: &Environment,
        now: &Environment,
        skipped: &mut Vec<Name>,
    ) -> Option<(usize, usize)> {
        let (before_then, before_now) = (
            self.draft.extensions.get(name),
            self.real.extensions.get(name),
        );
        let (from_then, from_now) = match self.apart.get(name) {
            Some(compared) => (*compared)?,
            None if self.real.has_same_rows(&self.draft, name) => {
                let rows = before_now.map_or(0, |journal| journal.state.len());
                (rows, rows)
            }
            None => return None,
        };
        let (then_rows, now_rows) = (
            &then.extensions.get(name)?.state,
            &now.extensions.get(name)?.state,
        );
        if then_rows.descriptor != now_rows.descriptor
            || before_then.is_some_and(|before| !then_rows.shares_structural_prefix(&before.state))
            || before_now.is_some_and(|before| !now_rows.shares_structural_prefix(&before.state))
        {
            return None;
        }
        let mut drafted = then_rows.entries_from(from_then);
        for row in now_rows.entries_from(from_now) {
            match (self.subject)(name, row) {
                Some(subject) if now.alone_has(then, &subject) => skipped.push(subject),
                _ if drafted.next() == Some(row) => {}
                _ => return None,
            }
        }
        drafted
            .next()
            .is_none()
            .then(|| (then_rows.len(), now_rows.len()))
    }

    /// Whether the journal `name` tells a reader the same in `now` as in `then`.
    fn reads_alike(&self, then: &Environment, now: &Environment, name: &Name) -> bool {
        self.validates_alike(then, now, name)
            && (now.has_same_rows(then, name)
                || self
                    .rows_after_the_last_step(name, then, now, &mut Vec::new())
                    .is_some())
    }

    /// Whether the world that the journal `name` is bound to alone, if it is, gives the same
    /// answers in `now` as in `then`.
    fn validates_alike(&self, then: &Environment, now: &Environment, name: &Name) -> bool {
        let is_as_in = |world: &Environment, last: &Environment| {
            let journal = world.extensions.get(name);
            journal.is_none_or(|journal| is_bound_as_in(journal, last, name))
        };
        is_as_in(then, &self.draft)
            && is_as_in(now, &self.real)
            && self.bound_alone.get(name).is_none_or(Bound::answers)
    }

    /// Whether what `observations` recorded of `then` is also so in `now`. Both have come from the
    /// last step, the one from the draft and the other from the real environment.
    pub fn answers(
        &self,
        then: &Environment,
        now: &Environment,
        observations: &Observations,
    ) -> bool {
        if self.has_ended
            || !comes_from(then, &self.draft)
            || !comes_from(now, &self.real)
            || observations.needs_unknown_proof()
            || then.has_untold_readers()
            || self.bound.as_ref().is_some_and(|bound| !bound.answers())
        {
            return false;
        }
        // What both have declared since then is the same, and `now` can have more.
        let mut added = now.names_added_since(&self.real);
        let mut late = Vec::new();
        for name in then.names_added_since(&self.draft) {
            if !now.has_same_constant(then, name) {
                return false;
            }
            match added.iter().position(|other| *other == name) {
                Some(at) => {
                    added.swap_remove(at);
                }
                None if self.extras.contains(name) && !self.skipped.contains(name) => {
                    late.push(name);
                }
                None => return false,
            }
        }
        let is_all = late.len() == self.extras.len() && added.is_empty() && !then.has_stand_ins();
        (is_all || observations.allows_additions())
            && !observations.any_was_absent(&added)
            && !observations.any_was_absent_of(&self.extras)
            && (now.same_extension_maps(then)
                || observations.journals_hold(&|journal| match journal {
                    Some(journal) => self.reads_alike(then, now, journal),
                    None => {
                        now.extensions.len() == then.extensions.len()
                            && now
                                .extensions
                                .iter()
                                .all(|(journal, _)| self.reads_alike(then, now, journal))
                    }
                }))
    }

    /// The draft that the last step led to.
    pub fn draft(&self) -> &Environment {
        &self.draft
    }

    /// What only the real environment had after the last step.
    pub fn only_real(&self) -> impl Iterator<Item = &Name> {
        self.extras.iter()
    }
}

/// Whether `journal`, named `name`, is bound to the same world alone as in `last`, or not at all.
fn is_bound_as_in(journal: &RegisteredExtension, last: &Environment, name: &Name) -> bool {
    match last.extensions.get(name) {
        Some(last) => journal.has_same_validation(last),
        None => journal.validation.is_none(),
    }
}

/// Whether `later` has all constants of `earlier`, unchanged.
fn has_declarations_of(later: &Environment, earlier: &Environment) -> bool {
    later.is_declaration_extension_of(earlier)
        && same_assumptions(&later.assumptions, &earlier.assumptions)
}

/// Whether `later` has all constants of `earlier`, unchanged, in the same import world.
fn comes_from(later: &Environment, earlier: &Environment) -> bool {
    has_declarations_of(later, earlier) && later.has_same_metadata_validation(earlier)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::constants::AxiomVal;
    use crate::extensions::{
        CheckpointSemantics, ExtensionDescriptor, MergeSemantics, PayloadProvenance,
    };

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

    fn constant(name: &str) -> Expr {
        Expr::const_(n(name), Vec::new())
    }

    fn axiom(name: &str) -> ConstantInfo {
        ConstantInfo::Axiom(AxiomVal {
            base: statement(name, Expr::sort(Level::zero())),
            is_unsafe: false,
        })
    }

    fn theorem(name: &str, type_: &str, value: &str) -> ConstantInfo {
        ConstantInfo::Thm(TheoremVal {
            base: statement(name, constant(type_)),
            value: constant(value),
            all: vec![n(name)],
        })
    }

    /// `P`, `Q` and `p`, and the empty journals `one` and `two`.
    fn world() -> Environment {
        let mut world = Environment::new();
        for name in ["P", "Q", "p"] {
            world = world.add_decl(axiom(name)).unwrap();
        }
        for name in ["one", "two"] {
            world = world
                .register_extension(ExtensionDescriptor {
                    name: n(name),
                    merge: MergeSemantics::AppendOrdered,
                    checkpoint: CheckpointSemantics::FullJournal,
                    provenance: PayloadProvenance::Understood,
                })
                .unwrap();
        }
        world
    }

    fn row(world: &Environment, journal: &str, row: u8) -> Environment {
        world.push_extension_entry(&n(journal), vec![row]).unwrap()
    }

    /// What `ask` reads of `draft`.
    fn asked(draft: &Environment, ask: impl Fn(&Environment)) -> Arc<Observations> {
        let (observed, observations) = draft.observed();
        ask(&observed);
        observations
    }

    fn holds(both: &Correspondence, now: &Environment, ask: impl Fn(&Environment)) -> bool {
        both.answers(both.draft(), now, &asked(both.draft(), ask))
    }

    #[test]
    fn a_stand_in_is_a_theorem_without_its_proof_and_marks_what_comes_after_it() {
        let world = world();
        assert!(!world.is_draft() && !world.has_assumptions());
        let draft = world.with_stand_in(statement("t", constant("P"))).unwrap();
        assert_eq!(draft.is_thm(&n("t")), Some(true));
        assert_eq!(draft.statement(&n("t")).unwrap().type_, constant("P"));
        assert!(draft.is_declaration_extension_of(&world));
        assert_eq!(draft.names_added_since(&world), [&n("t")]);
        let later = row(&draft.add_decl(axiom("after")).unwrap(), "one", 1);
        for draft in [&draft, &later] {
            assert!(draft.is_draft() && draft.has_assumptions() && !draft.is_provisional());
        }
        assert!(world.with_stand_in(statement("p", constant("P"))).is_err());
        // Uses in different universes do not unfold to the same thing.
        let mut universal = statement("u", constant("P"));
        universal.level_params = vec![n("v")];
        let draft = world.with_stand_in(universal).unwrap();
        let Some(ConstantInfo::Thm(theorem)) = draft.find(&n("u")) else {
            panic!("a theorem")
        };
        assert!(theorem.value.has_level_param() && is_stand_in(theorem));
        // Another line from the same start is not a draft.
        assert!(!world.add_decl(axiom("t")).unwrap().is_draft());
    }

    #[test]
    fn a_declaration_that_nobody_checked_is_there_as_it_is_and_marks_what_comes_after_it() {
        let world = world();
        let draft = world.with_unchecked(axiom("q")).unwrap();
        assert!(draft.is_draft() && draft.has_assumptions() && !draft.has_stand_ins());
        assert!(draft.add_decl(axiom("after")).unwrap().is_draft());
        assert!(world.with_unchecked(axiom("p")).is_err());
        assert!(!world.is_draft());
        // It is the same constant as one that has been checked, so the two worlds say the same.
        let real = world.add_decl(axiom("q")).unwrap();
        assert_eq!(draft.decl_digest(&n("q")), real.decl_digest(&n("q")));
        let mut both = Correspondence::new(&world);
        assert!(both.advance(&draft, &real));
        assert!(holds(&both, &real, |world| {
            assert_eq!(world.constants().count(), 4);
        }));
        // Another one of that name is not.
        let other = world.add_decl(theorem("q", "P", "p")).unwrap();
        assert!(!Correspondence::new(&world).advance(&draft, &other));
        // A stand-in after it still counts as one.
        let draft = draft.with_stand_in(statement("t", constant("P"))).unwrap();
        assert!(draft.has_stand_ins() && draft.is_draft());
    }

    #[test]
    fn a_draft_is_followed_as_long_as_it_only_lacks_something() {
        let start = world();
        let draft = start.with_stand_in(statement("t", constant("P"))).unwrap();
        let real = start.add_decl(axiom("t.aux")).unwrap();
        let real = real.add_decl(theorem("t", "P", "t.aux")).unwrap();
        let mut both = Correspondence::new(&start);
        assert!(both.advance(&draft, &real));
        // The same declaration in both, and one that only the real one has so far.
        let draft = draft.add_decl(axiom("same")).unwrap();
        let real = real.add_decl(axiom("same")).unwrap();
        let real = real.add_decl(axiom("sooner")).unwrap();
        assert!(both.advance(&draft, &real));
        let draft = draft.add_decl(axiom("sooner")).unwrap();
        assert!(both.advance(&draft, &real));
        assert!(holds(&both, &real, |world| {
            for name in ["t", "same", "sooner", "P"] {
                assert!(world.contains(&n(name)));
            }
        }));
        assert!(!holds(&both, &real, |world| assert!(
            !world.contains(&n("t.aux"))
        )));
        assert!(holds(&both, &real, |world| assert!(
            !world.contains(&n("other"))
        )));
    }

    #[test]
    fn a_draft_with_something_else_is_no_use_ever_after() {
        let start = world();
        let stand_in = start.with_stand_in(statement("t", constant("P"))).unwrap();
        for (draft, real) in [
            // Not there, another statement, another kind, and a stand-in for a stand-in.
            (stand_in.clone(), start.clone()),
            (
                stand_in.clone(),
                start.add_decl(theorem("t", "Q", "p")).unwrap(),
            ),
            (stand_in.clone(), start.add_decl(axiom("t")).unwrap()),
            (stand_in.clone(), stand_in.clone()),
            // Another proof, and another line.
            (
                start.add_decl(theorem("t", "P", "p")).unwrap(),
                start.add_decl(theorem("t", "P", "q")).unwrap(),
            ),
            (
                world().add_decl(axiom("t")).unwrap(),
                start.add_decl(axiom("t")).unwrap(),
            ),
        ] {
            let mut both = Correspondence::new(&start);
            assert!(!both.advance(&draft, &real));
            assert!(!both.advance(&draft, &real));
            assert!(!holds(&both, &real, |_| ()));
        }
    }

    #[test]
    fn a_proof_that_was_looked_at_is_missed_however_it_was_done() {
        let start = world();
        let draft = start.with_stand_in(statement("t", constant("P"))).unwrap();
        let real = start.add_decl(theorem("t", "P", "p")).unwrap();
        let mut both = Correspondence::new(&start);
        assert!(both.advance(&draft, &real));
        let proof = |world: &Environment| match world.find(&n("t")) {
            Some(ConstantInfo::Thm(theorem)) => theorem.clone(),
            other => panic!("{other:?}"),
        };
        assert!(holds(&both, &real, |world| drop(proof(world))));
        assert!(!holds(&both, &real, |world| {
            world.proof_of(&proof(world));
        }));
        let unfold = |world: &Environment| {
            let theorem = proof(world);
            let ExprNode::Const { name, .. } = theorem.value.node() else {
                panic!("a constant")
            };
            assert!(world.find(name).is_none());
        };
        assert!(!holds(&both, &real, unfold));
        // Also as a part of another record, and in a copy of it.
        let (observed, observations) = draft.observed();
        observed.relies_on(&asked(&draft, unfold).settled());
        assert!(!both.answers(&draft, &real, &observations.settled()));
        // A proof that the draft has can be looked at.
        let known = draft.add_decl(theorem("u", "P", "p")).unwrap();
        let real = real.add_decl(theorem("u", "P", "p")).unwrap();
        assert!(both.advance(&known, &real));
        assert!(holds(&both, &real, |world| {
            let Some(ConstantInfo::Thm(theorem)) = world.find(&n("u")) else {
                panic!("a theorem")
            };
            world.proof_of(theorem);
        }));
    }

    #[test]
    fn a_journal_holds_by_its_content() {
        let start = world();
        // Each writes its own rows, so nothing is shared.
        let draft = row(&start, "one", 1);
        let real = row(&row(&start, "one", 1), "two", 7);
        let mut both = Correspondence::new(&start);
        assert!(both.advance(&draft, &real));
        let read = |journal: &'static str| {
            move |world: &Environment| assert!(world.extension(&n(journal)).is_some())
        };
        assert!(holds(&both, &real, read("one")));
        assert!(!holds(&both, &real, read("two")));
        let every = |world: &Environment| {
            world.preserves_journals_from(&start);
        };
        assert!(!holds(&both, &real, every));
        let draft = row(&draft, "two", 7);
        assert!(both.advance(&draft, &real));
        assert!(holds(&both, &real, every));
        // The same rows in another order, or other rows of the same number.
        let now = row(&row(&real, "one", 2), "one", 3);
        let other = row(&row(&draft, "one", 3), "one", 2);
        assert!(both.advance(&other, &now));
        assert!(!holds(&both, &now, read("one")));
        assert!(holds(&both, &now, read("two")));
    }

    /// The rows 0 to 9 are about `d0` to `d9`, in both journals but only `one` says so.
    fn digits(start: &Environment) -> Correspondence {
        Correspondence::with_subjects(start, |journal, row| {
            (*journal == n("one") && row.payload[0] < 10)
                .then(|| n(&format!("d{}", row.payload[0])))
        })
    }

    #[test]
    fn rows_about_what_only_the_real_world_has_are_left_out() {
        let read = |journal: &'static str| {
            move |world: &Environment| assert!(world.extension(&n(journal)).is_some())
        };
        let start = row(&world(), "one", 50);
        let mut both = digits(&start);
        // A proof has declared `d1` and `d2` on the side.
        let mut real = start.clone();
        for (name, number) in [("d1", 1), ("d2", 2)] {
            real = row(&real.add_decl(axiom(name)).unwrap(), "one", number);
        }
        let (draft, real) = (row(&start, "one", 60), row(&real, "one", 60));
        assert!(both.advance(&draft, &real));
        assert!(holds(&both, &real, read("one")));
        assert!(!holds(&both, &real, |world| {
            read("one")(world);
            assert!(!world.contains(&n("d2")));
        }));
        // Also those of the command that the real world is in the middle of.
        let further = row(&real.add_decl(axiom("d3")).unwrap(), "one", 3);
        assert!(holds(&both, &further, read("one")));
        // A row that says something else, or is in only one of them, counts.
        assert!(!holds(&both, &row(&further, "one", 61), read("one")));
        assert!(!holds(&both, &row(&further, "one", 4), read("one")));
        let then = row(&draft, "one", 61);
        let now = row(&row(&further, "one", 62), "one", 61);
        assert!(!both.answers(&then, &now, &asked(&then, read("one"))));
        // As does a row about something that is there in both, or in neither.
        let known = |world: &Environment| world.add_decl(axiom("d5")).unwrap();
        for number in [5, 6] {
            let (then, now) = (known(&draft), row(&known(&further), "one", number));
            assert!(!both.answers(&then, &now, &asked(&then, read("one"))));
            let then = row(&then, "one", number);
            assert!(both.answers(&then, &now, &asked(&then, read("one"))));
        }
        // Nobody has said what the rows of the other journal are about.
        let silent = row(&real, "two", 1);
        assert!(both.advance(&draft, &silent));
        assert!(!holds(&both, &silent, read("two")));
        assert!(holds(&both, &silent, read("one")));
        // Once they differ they do so for good.
        assert!(both.advance(&row(&draft, "one", 70), &row(&silent, "one", 71)));
        let (then, now) = (row(both.draft(), "one", 80), row(&silent, "one", 71));
        assert!(both.advance(&then, &row(&now, "one", 80)));
        assert!(!holds(&both, &row(&now, "one", 80), read("one")));
    }

    #[test]
    fn a_draft_that_declares_later_what_was_left_out_has_missed_the_row() {
        let start = world();
        let mut both = digits(&start);
        let real = row(&start.add_decl(axiom("d1")).unwrap(), "one", 1);
        assert!(both.advance(&start, &real));
        let late = start.add_decl(axiom("d1")).unwrap();
        let read = |world: &Environment| assert!(world.extension(&n("one")).is_some());
        assert!(!both.answers(&late, &real, &asked(&late, read)));
        assert!(!both.advance(&late, &real));
    }

    #[test]
    fn worlds_that_are_bound_to_corresponding_ones_correspond() {
        let start = world();
        let draft = start.with_stand_in(statement("t", constant("P"))).unwrap();
        let real = start.add_decl(axiom("t.aux")).unwrap();
        let real = real.add_decl(theorem("t", "P", "t.aux")).unwrap();
        let then = draft.add_decl(axiom("hidden")).unwrap();
        let now = real.add_decl(axiom("hidden")).unwrap();
        let bound = |world: &Environment| start.with_imported_metadata_validation(world);
        let follows = |then: &Environment, now: &Environment| {
            let mut both = Correspondence::new(&start);
            both.advance(then, now).then_some(both)
        };
        // `hidden` was there when they were bound, or it was not.
        assert!(follows(&bound(&then), &bound(&now)).is_some());
        assert!(follows(&bound(&draft), &bound(&real)).is_some());
        // The real one does not have what the draft's has, or something else of that name, or only
        // one of them is bound.
        let unlike = real.add_decl(theorem("hidden", "P", "p")).unwrap();
        for now in [&real, &world(), &unlike] {
            assert!(follows(&bound(&then), &bound(now)).is_none());
        }
        assert!(follows(&bound(&then), &start).is_none());
        assert!(follows(&start, &bound(&now)).is_none());
        // The real one has more, which matters to who looked for it. A world without a theorem
        // keeps no record of that.
        let (less, more) = (bound(&draft), bound(&now));
        let both = follows(&less, &more).unwrap();
        assert!(holds(&both, &more, |_| ()));
        assert!(!validation(&less).contains(&n("hidden")));
        assert!(!holds(&both, &more, |_| ()));
        let both = follows(&bound(&start), &more).unwrap();
        assert!(!holds(&both, &more, |_| ()));
        // A row is validated in these worlds on both sides, or on neither.
        let late = |world: &Environment| row(&bound(world), "one", 1);
        let soon =
            |world: &Environment| row(&start, "one", 1).with_imported_metadata_validation(world);
        assert!(follows(&late(&then), &late(&now)).is_some());
        assert!(follows(&soon(&then), &soon(&now)).is_some());
        assert!(follows(&late(&then), &soon(&now)).is_none());
        assert!(follows(&soon(&then), &late(&now)).is_none());
        // The journals of these worlds are the ones that were bound.
        let then_other = soon(&then);
        let now_other = row(&start, "one", 2).with_imported_metadata_validation(&now);
        let both = follows(&then_other, &now_other).unwrap();
        assert!(holds(&both, &now_other, |_| ()));
        assert_eq!(then_other.metadata_validation_entries(&n("one")).count(), 1);
        assert!(holds(&both, &now_other, |_| ()));
        assert!(validation(&then_other).extension(&n("one")).is_some());
        assert!(!holds(&both, &now_other, |_| ()));
        // What anybody has asked of the draft's counts for everybody.
        let asks: [fn(&Environment); 3] = [
            |world| {
                let _ = world.contains(&n("t.aux"));
            },
            |world| assert!(world.constants().count() > 3),
            |world| {
                let Some(ConstantInfo::Thm(theorem)) = world.find(&n("t")) else {
                    panic!("a theorem")
                };
                world.proof_of(theorem);
            },
        ];
        for ask in asks {
            let (then, now) = (bound(&then), bound(&now));
            let mut both = follows(&then, &now).unwrap();
            assert!(both.advance(&then, &now));
            assert!(!validation(&then).contains(&n("other")));
            assert!(holds(&both, &now, |world| assert!(world.contains(&n("P")))));
            ask(validation(&now));
            assert!(holds(&both, &now, |_| ()));
            ask(validation(&then));
            assert!(!holds(&both, &now, |_| ()));
        }
        // Worlds without a theorem have nothing to hide, and keep no record.
        let (then, now) = (
            start.add_decl(axiom("both")).unwrap(),
            start.add_decl(axiom("both")).unwrap(),
        );
        let (then, now) = (bound(&then), bound(&now));
        assert!(validation(&then).observer.is_none());
        assert!(holds(&follows(&then, &now).unwrap(), &now, |_| ()));
    }

    /// The same if only the journal `one` is bound. What was asked of the world it is bound to
    /// matters to those who read that journal, and to nobody else.
    #[test]
    fn journals_that_are_bound_alone_to_corresponding_worlds_correspond() {
        let start = row(&world(), "one", 1);
        let draft = start.with_stand_in(statement("t", constant("P"))).unwrap();
        let real = start.add_decl(axiom("t.aux")).unwrap();
        let real = real.add_decl(theorem("t", "P", "t.aux")).unwrap();
        let then = draft.add_decl(axiom("hidden")).unwrap();
        let now = real.add_decl(axiom("hidden")).unwrap();
        let bound = |world: &Environment| start.with_journal_validated_in(&n("one"), world);
        let follows = |then: &Environment, now: &Environment| {
            let mut both = Correspondence::new(&start);
            both.advance(then, now).then_some(both)
        };
        assert!(follows(&bound(&then), &bound(&now)).is_some());
        let unlike = real.add_decl(theorem("hidden", "P", "p")).unwrap();
        for now in [&real, &world(), &unlike] {
            assert!(follows(&bound(&then), &bound(now)).is_none());
        }
        assert!(follows(&bound(&then), &start).is_none());
        assert!(follows(&start, &bound(&now)).is_none());
        // The same rows are validated there on both sides.
        let late = |world: &Environment| row(&bound(world), "one", 2);
        let soon =
            |world: &Environment| row(&start, "one", 2).with_journal_validated_in(&n("one"), world);
        assert!(follows(&late(&then), &late(&now)).is_some());
        assert!(follows(&soon(&then), &soon(&now)).is_some());
        assert!(follows(&late(&then), &soon(&now)).is_none());

        let read = |journal: &'static str| {
            move |world: &Environment| assert!(world.extension(&n(journal)).is_some())
        };
        let asks: [fn(&Environment); 2] = [
            |world| assert!(!world.contains(&n("t.aux"))),
            |world| {
                let Some(ConstantInfo::Thm(theorem)) = world.find(&n("t")) else {
                    panic!("a theorem")
                };
                world.proof_of(theorem);
            },
        ];
        for ask in asks {
            let (then, now) = (bound(&then), bound(&now));
            // Another journal has grown on both sides, so the shortcut for equal ones is no use.
            let (then, now) = (row(&then, "two", 1), row(&now, "two", 1));
            let mut both = follows(&then, &now).unwrap();
            assert!(both.advance(&then, &now));
            assert!(holds(&both, &now, read("one")) && holds(&both, &now, read("two")));
            let (_, own) = then.metadata_validation_entries(&n("one")).next().unwrap();
            ask(own);
            assert!(!holds(&both, &now, read("one")));
            assert!(holds(&both, &now, read("two")));
            // A later step binds it again, to worlds that nobody has asked anything.
            let (then, now) = (bound(&draft), bound(&real));
            let (then, now) = (row(&then, "two", 1), row(&now, "two", 1));
            assert!(both.advance(&then, &now));
            assert!(holds(&both, &now, read("one")));
        }
        // Between two steps only one side has been bound to something else.
        let (then, now) = (row(&bound(&then), "two", 1), row(&bound(&now), "two", 1));
        let both = follows(&then, &now).unwrap();
        let again = now.with_journal_validated_in(&n("one"), &unlike);
        assert!(!holds(&both, &again, read("one")));
        assert!(holds(&both, &again, read("two")));
        let ahead = then.with_journal_validated_in(&n("one"), &draft);
        assert!(!both.answers(&ahead, &now, &asked(&ahead, read("one"))));
    }

    fn validation(world: &Environment) -> &Environment {
        world.metadata_validation.as_deref().unwrap()
    }

    /// `to` with the constants of `from` that it does not have, one after the other as in an
    /// overlay over other imports.
    fn copied(to: &Environment, from: &Environment) -> Environment {
        let names = from.constant_names().filter(|name| !to.contains(name));
        names.fold(to.clone(), |to, name| {
            to.with_entry(from.entry(name).unwrap()).unwrap()
        })
    }

    #[test]
    fn a_copy_of_a_stand_in_still_reports_to_its_draft() {
        let start = world();
        let imports = start.add_decl(axiom("implementation")).unwrap();
        let draft = start.with_stand_in(statement("t", constant("P"))).unwrap();
        let draft = draft.add_decl(axiom("after")).unwrap();
        let real = start.add_decl(theorem("t", "P", "p")).unwrap();
        let real = real.add_decl(axiom("after")).unwrap();
        let unfold = |world: &Environment| {
            let Some(ConstantInfo::Thm(theorem)) = world.find(&n("t")) else {
                panic!("a theorem")
            };
            world.proof_of(theorem);
        };
        // Neither of these comes from the draft or from the real environment.
        let (then, now) = (copied(&imports, &draft), copied(&imports, &real));
        assert!(then.is_draft() && !now.is_draft());
        let mut private = Correspondence::new(&start);
        assert!(private.advance(&draft, &real));
        let mut public = Correspondence::new(&start);
        let bound = |world: &Environment| start.with_imported_metadata_validation(world);
        let (exported_then, exported_now) = (bound(&then), bound(&now));
        assert!(public.advance(&exported_then, &exported_now));
        assert!(holds(&public, &exported_now, |_| ()));
        unfold(validation(&exported_then));
        assert!(!holds(&public, &exported_now, |_| ()));
        // That one has a record, the copy itself has none.
        assert!(holds(&private, &real, |_| ()));
        unfold(&then);
        assert!(!holds(&private, &real, |_| ()));
        // A world with stand-ins of two drafts reports to one of them, so the other is of no use.
        let second = start.with_stand_in(statement("u", constant("P"))).unwrap();
        let first = start.with_stand_in(statement("t", constant("P"))).unwrap();
        assert!(!first.has_untold_readers() && !second.has_untold_readers());
        let mixed = copied(&copied(&imports, &first), &second);
        assert!(!first.has_untold_readers() && second.has_untold_readers());
        unfold(&mixed);
        assert!(first.has_untold_readers());
    }

    #[test]
    fn a_draft_that_was_asked_for_a_proof_without_a_record_is_no_use_ever_after() {
        let start = world();
        let real = start.add_decl(theorem("t", "P", "p")).unwrap();
        let unknown = || Name::num(Name::str(n("t"), UNKNOWN_PROOF), 0);
        let asks: [&dyn Fn(&Environment); 4] = [
            &|world| assert!(world.find(&unknown()).is_none()),
            &|world| assert!(!world.contains(&unknown())),
            &|world| assert!(world.statement(&unknown()).is_none()),
            &|world| {
                let Some(ConstantInfo::Thm(theorem)) = world.find(&n("t")) else {
                    panic!("a theorem")
                };
                world.proof_of(theorem);
            },
        ];
        for ask in asks {
            let draft = start.with_stand_in(statement("t", constant("P"))).unwrap();
            let mut both = Correspondence::new(&start);
            assert!(both.advance(&draft, &real));
            // Somebody with a record speaks for themselves, and other names say nothing.
            asked(&draft, ask);
            assert!(draft.find(&n("other")).is_none());
            assert!(holds(&both, &real, |_| ()));
            ask(&draft.add_decl(axiom("after")).unwrap());
            assert!(!holds(&both, &real, |_| ()));
            assert!(!both.advance(&draft, &real));
        }
    }

    #[test]
    fn what_was_added_since_counts_unless_both_have_it() {
        let start = world();
        let draft = start.with_stand_in(statement("t", constant("P"))).unwrap();
        let real = start.add_decl(theorem("t", "P", "p")).unwrap();
        let mut both = Correspondence::new(&start);
        assert!(both.advance(&draft, &real));
        let is_missing = |world: &Environment| assert!(!world.contains(&n("mine")));
        let now = real.add_decl(axiom("mine")).unwrap();
        assert!(!holds(&both, &now, is_missing));
        assert!(holds(&both, &now, |world| assert!(
            !world.contains(&n("other"))
        )));
        // A command that goes on after its first declaration in both.
        let then = draft.add_decl(axiom("mine")).unwrap();
        let goes_on = |world: &Environment| assert!(world.contains(&n("mine")));
        assert!(both.answers(&then, &now, &asked(&then, goes_on)));
        // Not where the other has not declared it, or something else of that name.
        assert!(!both.answers(&then, &real, &asked(&then, goes_on)));
        let other = real.add_decl(theorem("mine", "P", "p")).unwrap();
        assert!(!both.answers(&then, &other, &asked(&then, goes_on)));
        // What the real environment declared sooner is no surprise either.
        assert!(both.advance(&draft, &now));
        assert!(both.answers(&then, &now, &asked(&then, goes_on)));
        assert!(!holds(&both, &now, is_missing));
        let mut both = Correspondence::new(&start);
        assert!(both.advance(&draft, &real));
        // Who goes through all constants sees the stand-in, or the lack of one.
        let every = |world: &Environment| assert!(world.constants().count() > 3);
        assert!(!holds(&both, &real, every));
        let mut same = Correspondence::new(&start);
        assert!(same.advance(&start, &start));
        assert!(holds(&same, &start, |world| assert_eq!(
            world.constants().count(),
            3
        )));
        assert!(holds(&same, &now, |world| assert!(
            !world.contains(&n("other"))
        )));
        assert!(!holds(&same, &now, |world| assert!(
            !world.contains(&n("mine"))
        )));
        // Nothing holds of an environment that does not come from the real one.
        assert!(!holds(&both, &start, |_| ()));
        assert!(!holds(&both, &world(), |_| ()));
    }
}
