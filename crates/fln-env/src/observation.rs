//! What a computation learned from an environment that a later declaration could change.
//!
//! An admitted constant never changes, so a result computed in one environment also holds in a
//! later one that only adds declarations, unless the computation learned that something was
//! *not* there, went through all constants, or read a journal that has since grown. An observed
//! environment ([`Environment::observed`]) writes exactly those three things down, and
//! [`Environment::answers_as`] says whether a later environment still agrees with the record.
//!
//! Every environment derived from an observed one reports to the same record. The record is part
//! of a snapshot's identity ([`Environment::has_same_snapshot`]): a table some cache decoded for
//! another reader is not "the same snapshot", so the cache goes through its other test, which
//! names the journals and the absent constants the table depends on, and so reports them here.
//!
//! [`Environment::observed`]: crate::environment::Environment::observed
//! [`Environment::answers_as`]: crate::environment::Environment::answers_as
//! [`Environment::has_same_snapshot`]: crate::environment::Environment::has_same_snapshot
use crate::environment::draft;
use fln_core::fast_map::FastSet;
use fln_core::name::Name;
use std::collections::BTreeSet;
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

/// The record an observed environment writes to. It only grows.
#[derive(Debug, Default)]
pub struct Observations {
    seen: Mutex<Seen>,
}

/// The hashes of a set's names, as far as 4,096 bits hold them. A name that has no mark is not in
/// the set, which is nearly always so for the names the command loop asks about: those declared
/// since a worker began on a theorem.
#[derive(Debug, Clone)]
struct Marks([u64; 64]);

impl Default for Marks {
    fn default() -> Self {
        Self([0; 64])
    }
}

impl Marks {
    fn place(name: &Name) -> (usize, u64) {
        let hash = name.hash();
        (((hash >> 6) & 63) as usize, 1 << (hash & 63))
    }

    fn mark(&mut self, name: &Name) {
        let (word, bit) = Self::place(name);
        self.0[word] |= bit;
    }

    fn has(&self, name: &Name) -> bool {
        let (word, bit) = Self::place(name);
        self.0[word] & bit != 0
    }
}

#[derive(Debug, Default)]
struct Seen {
    absent: FastSet<Name>,
    /// Those of `absent`.
    marks: Marks,
    journals: FastSet<Name>,
    every_journal: bool,
    every_constant: bool,
    /// Whether a proof was looked at that a draft does not have ([`crate::environment::draft`]).
    unknown_proof: bool,
    /// The records of earlier computations whose results were used again.
    parts: Vec<Arc<Observations>>,
}

impl Seen {
    fn was_absent(&self, name: &Name) -> bool {
        self.marks.has(name) && self.absent.contains(name)
    }

    fn add_absent(&mut self, name: &Name) {
        if !self.was_absent(name) {
            self.unknown_proof |= draft::is_unknown_proof(name);
            self.marks.mark(name);
            self.absent.insert(name.clone());
        }
    }
}

impl Observations {
    fn seen(&self) -> MutexGuard<'_, Seen> {
        // Each update is one insertion, so a reader that panicked left a complete record.
        self.seen.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Record an absence as a reader would, for a test of a consumer in another crate.
    #[doc(hidden)]
    pub fn absent_for_test(&self, name: &Name) {
        self.absent(name);
    }

    pub(crate) fn absent(&self, name: &Name) {
        self.seen().add_absent(name);
    }

    pub(crate) fn all_absent(&self, names: &BTreeSet<Name>) {
        if names.is_empty() {
            return;
        }
        let mut seen = self.seen();
        for name in names {
            seen.add_absent(name);
        }
    }

    pub(crate) fn journal(&self, name: &Name) {
        let mut seen = self.seen();
        if !seen.journals.contains(name) {
            seen.journals.insert(name.clone());
        }
    }

    pub(crate) fn every_journal(&self) {
        self.seen().every_journal = true;
    }

    pub(crate) fn every_constant(&self) {
        self.seen().every_constant = true;
    }

    pub(crate) fn unknown_proof(&self) {
        self.seen().unknown_proof = true;
    }

    /// Whether the proof of a theorem was looked at in a draft that does not have it.
    pub(crate) fn needs_unknown_proof(&self) -> bool {
        let seen = self.seen();
        seen.unknown_proof || seen.parts.iter().any(|part| part.needs_unknown_proof())
    }

    /// The record as it is now, to keep beside a finished result. Tables that some cache decoded
    /// during the computation still report to the original when they are compared later.
    #[must_use]
    pub fn settled(&self) -> Arc<Self> {
        let seen = self.seen();
        Arc::new(Self {
            seen: Mutex::new(Seen {
                absent: seen.absent.clone(),
                marks: seen.marks.clone(),
                journals: seen.journals.clone(),
                every_journal: seen.every_journal,
                every_constant: seen.every_constant,
                unknown_proof: seen.unknown_proof,
                parts: seen.parts.clone(),
            }),
        })
    }

    pub(crate) fn include(&self, part: &Arc<Self>) {
        let mut seen = self.seen();
        if !seen.parts.iter().any(|known| Arc::ptr_eq(known, part)) {
            seen.parts.push(Arc::clone(part));
        }
    }

    /// Whether the record allows constants to have been added at all.
    pub(crate) fn allows_additions(&self) -> bool {
        let seen = self.seen();
        !seen.every_constant && seen.parts.iter().all(|part| part.allows_additions())
    }

    /// Whether `name` was looked up and not found.
    pub fn was_absent(&self, name: &Name) -> bool {
        let seen = self.seen();
        seen.was_absent(name) || seen.parts.iter().any(|part| part.was_absent(name))
    }

    /// Whether any of `names` was looked up and not found.
    pub(crate) fn any_was_absent(&self, names: &[&Name]) -> bool {
        let seen = self.seen();
        names.iter().any(|name| seen.was_absent(name))
            || seen.parts.iter().any(|part| part.any_was_absent(names))
    }

    /// Whether any name of `present` was looked up and not found. For a set that can be larger than
    /// what one computation looks for.
    pub(crate) fn any_was_absent_of(&self, present: &FastSet<Name>) -> bool {
        let seen = self.seen();
        (if present.len() < seen.absent.len() {
            present.iter().any(|name| seen.was_absent(name))
        } else {
            seen.absent.iter().any(|name| present.contains(name))
        }) || seen
            .parts
            .iter()
            .any(|part| part.any_was_absent_of(present))
    }

    /// Whether every journal the record depends on is one that `unchanged` accepts. `None` asks
    /// about all journals at once.
    pub(crate) fn journals_hold(&self, unchanged: &dyn Fn(Option<&Name>) -> bool) -> bool {
        let seen = self.seen();
        (!seen.every_journal || unchanged(None))
            && seen.journals.iter().all(|name| unchanged(Some(name)))
            && seen.parts.iter().all(|part| part.journals_hold(unchanged))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exactly_the_names_looked_for_in_vain_are_reported() {
        let name = |number: u32| Name::from_components(["n", &format!("{number}")]);
        let (own, part) = (Observations::default(), Arc::new(Observations::default()));
        for number in 0..600 {
            match number % 4 {
                0 => own.absent(&name(number)),
                1 => part.all_absent(&BTreeSet::from([name(number), name(number + 4)])),
                _ => {}
            }
        }
        own.include(&part);
        // More names than there are marks, so that some share one with a recorded name.
        let all: Vec<_> = (0..6000).map(name).collect();
        for record in [&own, &*own.settled()] {
            for (number, name) in all.iter().enumerate() {
                let absent = number < 600 && number % 4 < 2 || number == 601;
                assert_eq!(record.was_absent(name), absent, "{number}");
                assert_eq!(record.any_was_absent(&[&all[2], name]), absent, "{number}");
            }
            assert!(!record.any_was_absent(&[]));
        }
    }
}
