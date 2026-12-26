//! Tables of unknowns that are copied by sharing them.
//!
//! The elaborator copies its state before each attempt that it may have to take back, and
//! instance search makes such attempts for every goal. The table of every unknown declared so
//! far is part of that state, and most attempts change a few entries of it or none. A copy of
//! this table is one pointer. A change rebuilds the path to its entry and leaves every other
//! copy as it was.
//!
//! The order of iteration depends on the entries alone, never on how they got there.

use fln_core::expr::MVarId;
use fln_core::level::LMVarId;
use fln_core::name::Name;
use fln_env::pmap::PMap;

/// An identity that is a name of its own kind.
pub trait Identity: Clone {
    fn name(&self) -> &Name;
}

impl Identity for Name {
    fn name(&self) -> &Name {
        self
    }
}

impl Identity for MVarId {
    fn name(&self) -> &Name {
        &self.0
    }
}

impl Identity for LMVarId {
    fn name(&self) -> &Name {
        &self.0
    }
}

#[derive(Clone, PartialEq, Eq)]
struct Entry<K, V> {
    id: K,
    value: V,
}

/// A map from identities to values whose copies share their entries.
#[derive(Clone, PartialEq, Eq)]
pub struct SharedTable<K: Clone, V: Clone>(PMap<Name, Entry<K, V>>);

/// A set of identities whose copies share their members.
pub type SharedSet<K> = SharedTable<K, ()>;

impl<K: Clone, V: Clone> Default for SharedTable<K, V> {
    fn default() -> Self {
        Self(PMap::new())
    }
}

impl<K: Clone + std::fmt::Debug, V: Clone + std::fmt::Debug> std::fmt::Debug for SharedTable<K, V> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let entries = self.0.iter().map(|(_, entry)| (&entry.id, &entry.value));
        f.debug_map().entries(entries).finish()
    }
}

impl<K: Identity, V: Clone> SharedTable<K, V> {
    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn get(&self, id: &K) -> Option<&V> {
        self.0.get(id.name()).map(|entry| &entry.value)
    }

    pub fn contains_key(&self, id: &K) -> bool {
        self.0.contains_key(id.name())
    }

    pub fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        self.0.iter().map(|(_, entry)| (&entry.id, &entry.value))
    }

    pub fn keys(&self) -> impl Iterator<Item = &K> {
        self.iter().map(|(id, _)| id)
    }

    pub fn values(&self) -> impl Iterator<Item = &V> {
        self.iter().map(|(_, value)| value)
    }

    /// Bind `id` to `value`. Answers with the value it had.
    pub(crate) fn insert(&mut self, id: K, value: V) -> Option<V> {
        let before = self.get(&id).cloned();
        let name = id.name().clone();
        self.0 = self.0.insert(name, Entry { id, value });
        before
    }

    /// Take `id` out. Answers with the value it had.
    pub(crate) fn remove(&mut self, id: &K) -> Option<V> {
        let before = self.get(id).cloned()?;
        self.0 = self.0.remove(id.name());
        Some(before)
    }

    /// Change the value of `id`, which must be here.
    pub(crate) fn change(&mut self, id: &K, change: impl FnOnce(&mut V)) -> Option<()> {
        let mut value = self.get(id)?.clone();
        change(&mut value);
        self.insert(id.clone(), value);
        Some(())
    }
}

impl<K: Identity> SharedTable<K, SharedSet<K>> {
    /// Put `member` into the set of `id`. Answers whether it was not in it.
    pub(crate) fn insert_member(&mut self, id: &K, member: &K) -> bool {
        let mut members = match self.get(id) {
            Some(members) if members.contains_key(member) => return false,
            Some(members) => members.clone(),
            None => SharedSet::default(),
        };
        members.insert(member.clone(), ());
        self.insert(id.clone(), members);
        true
    }

    /// Take `member` out of the set of `id`. A set without members is not kept.
    pub(crate) fn remove_member(&mut self, id: &K, member: &K) {
        let Some(mut members) = self.get(id).cloned() else {
            return;
        };
        if members.remove(member).is_none() {
            return;
        }
        if members.is_empty() {
            self.remove(id);
        } else {
            self.insert(id.clone(), members);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::{HashMap, HashSet};

    fn id(number: u64) -> MVarId {
        MVarId(Name::num(Name::from_components(["_uniq"]), number))
    }

    /// The table, the set in it and each copy ever taken answer like the maps of the standard
    /// library under the same changes, whatever was done to the other copies since.
    #[test]
    fn copies_answer_like_deep_copies_of_a_plain_map() {
        type Sets = HashMap<MVarId, HashSet<MVarId>>;
        let mut state = 0x9E37_79B9_7F4A_7C15u64;
        let mut next = |bound: u64| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state % bound
        };
        let mut table = SharedTable::<MVarId, u64>::default();
        let mut plain = HashMap::<MVarId, u64>::new();
        let mut sets = SharedTable::<MVarId, SharedSet<MVarId>>::default();
        let mut plain_sets = Sets::new();
        let mut copies = Vec::new();
        for step in 0..6_000 {
            let key = id(next(300));
            match next(8) {
                0..=3 => assert_eq!(table.insert(key.clone(), step), plain.insert(key, step)),
                4 => assert_eq!(table.remove(&key), plain.remove(&key)),
                5 => {
                    let known = plain.get_mut(&key).map(|value| *value += 1);
                    assert_eq!(table.change(&key, |value| *value += 1), known);
                }
                6 => {
                    let member = id(next(12));
                    let added = plain_sets
                        .entry(key.clone())
                        .or_default()
                        .insert(member.clone());
                    assert_eq!(sets.insert_member(&key, &member), added);
                }
                _ => {
                    let member = id(next(12));
                    sets.remove_member(&key, &member);
                    if let Some(members) = plain_sets.get_mut(&key) {
                        members.remove(&member);
                        if members.is_empty() {
                            plain_sets.remove(&key);
                        }
                    }
                }
            }
            if step % 97 == 0 {
                copies.push((
                    table.clone(),
                    plain.clone(),
                    sets.clone(),
                    plain_sets.clone(),
                ));
                if copies.len() > 20 {
                    let at = usize::try_from(next(20)).unwrap();
                    (table, plain, sets, plain_sets) = copies.swap_remove(at);
                }
            }
        }
        copies.push((table, plain, sets, plain_sets));
        for (table, plain, sets, plain_sets) in &copies {
            assert!(!plain.is_empty() && !plain_sets.is_empty());
            assert_eq!(
                (table.len(), table.is_empty()),
                (plain.len(), plain.is_empty())
            );
            let read: HashMap<_, _> = table
                .iter()
                .map(|(id, value)| (id.clone(), *value))
                .collect();
            assert_eq!(&read, plain);
            assert_eq!(table.keys().count(), table.values().count());
            let read: Sets = sets
                .iter()
                .map(|(id, members)| (id.clone(), members.keys().cloned().collect()))
                .collect();
            assert_eq!(&read, plain_sets);
            for key in (0..310).map(id) {
                assert_eq!(table.get(&key), plain.get(&key));
                assert_eq!(table.contains_key(&key), plain.contains_key(&key));
            }
            // Equality is about the entries, not about how they got there.
            let mut entries: Vec<_> = plain.iter().collect();
            entries.sort_by(|a, b| b.0.0.cmp(&a.0.0));
            let mut rebuilt = SharedTable::default();
            for (id, value) in entries {
                rebuilt.insert(id.clone(), *value);
            }
            assert_eq!(&rebuilt, table);
            assert!(rebuilt.keys().eq(table.keys()));
        }
    }
}
