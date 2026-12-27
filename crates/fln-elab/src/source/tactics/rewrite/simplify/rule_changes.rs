//! What becomes of a table about the registered rules when a few of them change.
//!
//! The library registers thousands of `simp` rules, and a source file adds its own one at a time.
//! What a call of `simp` looks up about the registered rules is a function of each rule and of its
//! position. So the tables after a change are made from the last ones: a rule that stayed keeps
//! what is known about it, at a position that may have moved, and only a new rule is looked at.

use super::*;
use scope::simp::SimpEntry;
use std::ops::Range;

/// With more changes than this a table is made from the start.
const MOST_CHANGES: usize = 256;

/// Rules that lie one after the other in both lists.
#[derive(Clone, Copy)]
struct Run {
    old: usize,
    new: usize,
    len: usize,
}

/// How one list of registered rules came from another.
pub(super) struct RuleChanges {
    kept: Vec<Run>,
    old_len: usize,
    new_len: usize,
}

impl RuleChanges {
    /// `None` if they are too many to follow.
    pub(super) fn between<'r>(
        old: &[SimpEntry],
        new: impl ExactSizeIterator<Item = &'r SimpEntry>,
    ) -> Option<Self> {
        let mut changes = Self::all_new(new.len());
        changes.old_len = old.len();
        let mut known = 0;
        let mut count = 0;
        for (place, rule) in new.enumerate() {
            // Both lists are in their order of application. Where they are not, a rule may be
            // taken for one that went and one that came, which is no less true.
            let stayed = loop {
                match old.get(known) {
                    Some(entry) if std::ptr::eq(entry, rule) || entry == rule => break true,
                    Some(entry) if entry.applies_before(rule).is_le() => known += 1,
                    _ => break false,
                }
                count += 1;
                if count > MOST_CHANGES {
                    return None;
                }
            };
            if stayed {
                changes.keep(Run {
                    old: known,
                    new: place,
                    len: 1,
                });
                known += 1;
            } else {
                count += 1;
                if count > MOST_CHANGES {
                    return None;
                }
            }
        }
        (count + old.len() - known <= MOST_CHANGES).then_some(changes)
    }

    /// From no rule at all to `len` of them.
    pub(super) fn all_new(len: usize) -> Self {
        Self {
            kept: Vec::new(),
            old_len: 0,
            new_len: len,
        }
    }

    fn keep(&mut self, next: Run) {
        match self.kept.last_mut() {
            Some(run) if run.old + run.len == next.old && run.new + run.len == next.new => {
                run.len += next.len;
            }
            _ => self.kept.push(next),
        }
    }

    /// The same changes in the shorter lists of the rules that `old` and `new` mark. They have a
    /// mark for each rule, and a rule that stayed has the same in both.
    pub(super) fn among<T>(&self, old: &[T], new: &[T], marked: impl Fn(&T) -> bool) -> Self {
        let count = |marks: &[T]| marks.iter().filter(|mark| marked(mark)).count();
        let mut changes = Self::all_new(0);
        let mut seen = Run {
            old: 0,
            new: 0,
            len: 0,
        };
        for run in &self.kept {
            changes.old_len += count(&old[seen.old + seen.len..run.old]);
            changes.new_len += count(&new[seen.new + seen.len..run.new]);
            let len = count(&old[run.old..run.old + run.len]);
            if len > 0 {
                changes.keep(Run {
                    old: changes.old_len,
                    new: changes.new_len,
                    len,
                });
            }
            changes.old_len += len;
            changes.new_len += len;
            seen = *run;
        }
        changes.old_len += count(&old[seen.old + seen.len..]);
        changes.new_len += count(&new[seen.new + seen.len..]);
        changes
    }

    /// Whether there are none.
    fn is_empty(&self) -> bool {
        self.old_len == self.new_len && self.undisturbed() == self.old_len
    }

    /// Where the old rule at `position` is now.
    pub(super) fn at(&self, position: usize) -> Option<usize> {
        let runs = self.kept.partition_point(|run| run.old <= position);
        let run = &self.kept[runs.checked_sub(1)?];
        let within = position - run.old;
        (within < run.len).then(|| run.new + within)
    }

    /// How many rules, from the first on, are where they were.
    fn undisturbed(&self) -> usize {
        match self.kept.first() {
            Some(Run {
                old: 0,
                new: 0,
                len,
            }) => *len,
            _ => 0,
        }
    }

    /// The places of the rules that are new.
    pub(super) fn added(&self) -> impl Iterator<Item = Range<usize>> + '_ {
        let ends = self.kept.iter().map(|run| run.new).chain([self.new_len]);
        let starts = std::iter::once(0).chain(self.kept.iter().map(|run| run.new + run.len));
        starts
            .zip(ends)
            .map(|(start, end)| start..end)
            .filter(|gap| !gap.is_empty())
    }

    /// The old positions of the rules that are gone.
    pub(super) fn gone(&self) -> impl Iterator<Item = usize> + '_ {
        let ends = self.kept.iter().map(|run| run.old).chain([self.old_len]);
        let starts = std::iter::once(0).chain(self.kept.iter().map(|run| run.old + run.len));
        starts.zip(ends).flat_map(|(start, end)| start..end)
    }

    /// What `old` has for each old rule, for each rule there is now. `new` has it for those that
    /// are new, in order.
    pub(super) fn carry<T: Clone>(&self, old: &[T], new: Vec<T>) -> Vec<T> {
        debug_assert_eq!(old.len(), self.old_len);
        let mut new = new.into_iter();
        let mut all = Vec::with_capacity(self.new_len);
        for run in &self.kept {
            all.extend(new.by_ref().take(run.new - all.len()));
            all.extend_from_slice(&old[run.old..run.old + run.len]);
        }
        all.extend(new);
        debug_assert_eq!(all.len(), self.new_len);
        all
    }

    /// For tables about these rules alone.
    pub(super) fn in_place(&self) -> MovedRun<'_> {
        MovedRun {
            changes: self,
            from: 0,
            to: 0,
        }
    }
}

/// A run of registered rules among the rules of a call: where it began in the call before and
/// where it begins in this one, and what became of its rules.
pub(super) struct MovedRun<'c> {
    pub(super) changes: &'c RuleChanges,
    pub(super) from: usize,
    pub(super) to: usize,
}

impl MovedRun<'_> {
    fn at(&self, position: usize) -> Option<usize> {
        Some(self.changes.at(position - self.from)? + self.to)
    }

    /// Whether the rule at `position`, and so each before it, is where it was.
    fn stays(&self, position: usize) -> bool {
        self.from == self.to && position - self.from < self.changes.undisturbed()
    }

    /// The positions `old` in the call before, with the positions `new` in this one.
    pub(super) fn positions(&self, old: &[usize], new: Vec<usize>) -> Vec<usize> {
        let mut all: Vec<usize> = old.iter().filter_map(|old| self.at(*old)).collect();
        if !new.is_empty() {
            all.extend(new);
            all.sort_unstable();
        }
        all
    }

    /// The same for positions that have something with them.
    fn with<T: Clone>(
        &self,
        old: &Arc<Vec<(usize, T)>>,
        new: Vec<(usize, T)>,
    ) -> Arc<Vec<(usize, T)>> {
        if new.is_empty() && old.last().is_none_or(|last| self.stays(last.0)) {
            return Arc::clone(old);
        }
        let moved = |(position, item): &(usize, T)| Some((self.at(*position)?, item.clone()));
        let mut all: Vec<(usize, T)> = old.iter().filter_map(moved).collect();
        if !new.is_empty() {
            all.extend(new);
            all.sort_by_key(|(position, _)| *position);
        }
        Arc::new(all)
    }
}

impl SharedRules {
    /// The rules under the heads of their keys after `changes`. `fresh` has the new ones.
    pub(super) fn changed(&self, changes: &RuleChanges, mut fresh: RuleLists) -> Self {
        let run = changes.in_place();
        let mut filters = Arc::clone(&self.filters);
        let mut filter_again = |head: &Name, list: &[KeyedRule]| {
            let filter = Self::filter(list);
            if filter.is_some() || filters.contains_key(head) {
                let filters = Arc::make_mut(&mut filters);
                match filter {
                    Some(filter) => filters.insert(head.clone(), filter),
                    None => filters.remove(head),
                };
            }
        };
        let mut lists = self.lists.clone();
        lists.retain(|head, list| {
            let new = fresh
                .remove(head)
                .map_or_else(Vec::new, Arc::unwrap_or_clone);
            let has_new = !new.is_empty();
            let next = run.with(list, new);
            // A filter counts the rules of its list. Where they lie among all does not matter.
            if has_new || next.len() < list.len() {
                filter_again(head, &next);
            }
            *list = next;
            !list.is_empty()
        });
        for (head, list) in fresh {
            filter_again(&head, &list);
            lists.insert(head, list);
        }
        Self { lists, filters }
    }

    /// What finds the rules of `list` that may apply, if the list is worth it.
    fn filter(list: &[KeyedRule]) -> Option<Arc<key_filter::KeyFilter>> {
        let keys: Vec<_> = list.iter().map(|(_, key)| key).collect();
        key_filter::KeyFilter::of(&keys).map(Arc::new)
    }

    pub(super) fn of(lists: RuleLists) -> Self {
        Self::default().changed(&RuleChanges::all_new(0), lists)
    }
}

#[cfg(test)]
impl SharedRules {
    /// The rules under each head, and those that the filter there finds for each of them.
    pub(super) fn described(&self) -> Vec<String> {
        let mut all: Vec<_> = self
            .lists
            .iter()
            .map(|(head, list)| {
                let filter = self.filters.get(head);
                let find = |(_, key): &KeyedRule| {
                    filter.map(|filter| filter.matching(std::slice::from_ref(&key.args)))
                };
                let found: Vec<_> = list.iter().map(find).collect();
                format!("{head:?} {list:?} {found:?}")
            })
            .collect();
        all.sort();
        all.push(format!("{} filters", self.filters.len()));
        all
    }
}

impl PostRuleIndex {
    /// Whether [`Self::changed`] can follow `run`. Looking at a definition to unfold is charged,
    /// and so is finding the type at which a rule without a key rewrites. If one of these is gone,
    /// what it was charged is not known apart; and another rule may still name the definition.
    pub(super) fn keeps_charged_rules(&self, run: &MovedRun<'_>) -> bool {
        // All that is noted of definitions comes from the rules in the first list.
        let mut definitions = self.premise_unfold_rules.iter();
        let mut unkeyed = self.unkeyed.iter();
        definitions.all(|position| run.at(*position).is_some())
            && unkeyed.all(|(position, ..)| run.at(*position).is_some())
    }

    /// The index of a run of registered rules, made from this one of the run before. `fresh` has
    /// the rules that are new.
    pub(super) fn changed(&self, run: &MovedRun<'_>, fresh: Self) -> Self {
        let Self {
            permute: _,
            node_permute: _,
            global_permute: _,
            global_has_perm_rule: _,
            by_head: RulesByHead { own, shared },
            by_fvar,
            unkeyed,
            unfold_rules,
            unfold_rule_defs,
            undeclared,
            premise_unfold_rules,
            procedure_rules,
            dsimprocs,
            prove_rules,
            pre_theorems,
            conditionals,
            conditional_rules,
            conditional_selections,
            unfold_def_names,
            discharger_rule,
            has_local_assumption,
            has_decide,
            has_auto_unfold,
            groups: _,
            local_locations,
            local_permutes,
        } = self;
        // Registered rules have none of these.
        debug_assert!(own.is_empty() && by_fvar.is_empty() && procedure_rules.is_empty());
        debug_assert!(conditionals.is_empty() && conditional_rules.is_empty());
        debug_assert!(discharger_rule.is_none() && !has_local_assumption);
        debug_assert!(!has_decide && !has_auto_unfold && *dsimprocs == NatSimprocs::default());
        debug_assert!(local_locations.is_empty() && local_permutes.is_empty());
        // An index with such a rule is not kept.
        debug_assert!(undeclared.is_empty());
        let new = fresh.by_head.counted_from(run.to);
        let shared = match shared {
            Some(shared) if run.changes.is_empty() => Arc::clone(&shared.rules),
            Some(shared) => Arc::new(shared.rules.changed(run.changes, new)),
            None => Arc::new(SharedRules::of(new)),
        };
        let unkeyed = {
            let moved = |(position, arity, carrier): &(usize, usize, Option<RigidTypeHead>)| {
                Some((run.at(*position)?, *arity, carrier.clone()))
            };
            let mut all: Vec<_> = unkeyed.iter().filter_map(moved).collect();
            all.extend(fresh.unkeyed);
            all.sort_by_key(|(position, ..)| *position);
            all
        };
        let mut selections = Arc::clone(conditional_selections);
        if !fresh.conditional_selections.definitions.is_empty() {
            let new = Arc::unwrap_or_clone(fresh.conditional_selections);
            let selections = Arc::make_mut(&mut selections);
            selections.definitions.extend(new.definitions);
        }
        let mut names = Arc::clone(unfold_def_names);
        if !fresh.unfold_def_names.is_empty() {
            Arc::make_mut(&mut names).extend(Arc::unwrap_or_clone(fresh.unfold_def_names));
        }
        let all_stay = unfold_rules.last().is_none_or(|last| run.stays(*last));
        let unfold_rule_defs = if all_stay && fresh.unfold_rule_defs.is_empty() {
            Arc::clone(unfold_rule_defs)
        } else {
            let moved = |(at, name): (&usize, &Name)| Some((run.at(*at)?, name.clone()));
            let mut all: FastMap<usize, Name> = unfold_rule_defs.iter().filter_map(moved).collect();
            all.extend(Arc::unwrap_or_clone(fresh.unfold_rule_defs));
            Arc::new(all)
        };
        Self {
            by_head: RulesByHead {
                own: RuleLists::default(),
                shared: Some(SharedRun {
                    start: run.to,
                    rules: shared,
                }),
            },
            unkeyed,
            unfold_rules: run.positions(unfold_rules, fresh.unfold_rules),
            unfold_rule_defs,
            undeclared: fresh.undeclared,
            premise_unfold_rules: run.positions(premise_unfold_rules, fresh.premise_unfold_rules),
            prove_rules: run.positions(prove_rules, fresh.prove_rules),
            pre_theorems: run.with(pre_theorems, Arc::unwrap_or_clone(fresh.pre_theorems)),
            conditional_selections: selections,
            unfold_def_names: names,
            // There is no boundary in a run, so all its rules are in the first group.
            groups: vec![0; run.changes.new_len],
            ..Self::default()
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rule(name: usize, priority: u32, order: usize) -> SimpEntry {
        SimpEntry {
            declaration: Name::from_components([format!("rule{name}").as_str()]),
            proof: None,
            priority,
            reverse: false,
            post: true,
            order,
        }
    }

    fn rules(count: usize) -> Vec<SimpEntry> {
        (0..count).map(|at| rule(at, 1000, at)).collect()
    }

    /// What is new in the second of two lists, as `carry` wants it.
    fn new_ones<T: Clone>(changes: &RuleChanges, all: &[T]) -> Vec<T> {
        let places = changes.added().flatten();
        places.map(|place| all[place].clone()).collect()
    }

    /// From every list of up to six rules to every other.
    #[test]
    fn the_changes_lead_from_every_list_to_every_other() {
        let all: Vec<SimpEntry> = (0..6)
            .map(|at| rule(at, if at < 4 { 1000 } else { 100 }, at))
            .collect();
        let chosen = |set: u32| -> Vec<SimpEntry> {
            let rules = all.iter().enumerate();
            rules
                .filter(|(at, _)| set & (1 << at) != 0)
                .map(|(_, rule)| rule.clone())
                .collect()
        };
        let is_odd = |rule: &SimpEntry| rule.order % 2 == 1;
        let odd = |list: &[SimpEntry]| -> Vec<SimpEntry> {
            list.iter().filter(|rule| is_odd(rule)).cloned().collect()
        };
        for old in 0..1 << all.len() {
            for new in 0..1 << all.len() {
                let (old, new) = (chosen(old), chosen(new));
                let changes = RuleChanges::between(&old, new.iter()).unwrap();
                let among = changes.among(&old, &new, is_odd);
                for (changes, old, new) in [
                    (changes, old.clone(), new.clone()),
                    (among, odd(&old), odd(&new)),
                ] {
                    for (at, rule) in old.iter().enumerate() {
                        let there = new.iter().position(|known| known == rule);
                        assert_eq!(changes.at(at), there);
                    }
                    let gone: Vec<_> = changes.gone().collect();
                    let is_gone = |at: &usize| !new.contains(&old[*at]);
                    assert_eq!(gone, (0..old.len()).filter(is_gone).collect::<Vec<_>>());
                    let added: Vec<_> = changes.added().flatten().collect();
                    let is_new = |at: &usize| !old.contains(&new[*at]);
                    assert_eq!(added, (0..new.len()).filter(is_new).collect::<Vec<_>>());
                    assert_eq!(changes.carry(&old, new_ones(&changes, &new)), new);
                    let same = old.iter().zip(&new).take_while(|(old, new)| old == new);
                    assert_eq!(changes.undisturbed(), same.count());
                    let all: Vec<_> = (0..old.len()).collect();
                    let moved = changes.in_place().positions(&all, added);
                    assert_eq!(moved, (0..new.len()).collect::<Vec<_>>());
                }
            }
        }
    }

    #[test]
    fn a_rule_with_another_priority_is_gone_and_new() {
        let old = [rule(0, 1000, 0), rule(1, 1000, 1), rule(2, 1000, 2)];
        let new = [rule(0, 1000, 0), rule(2, 1000, 2), rule(1, 100, 1)];
        let changes = RuleChanges::between(&old, new.iter()).unwrap();
        assert_eq!([0, 1, 2].map(|at| changes.at(at)), [Some(0), None, Some(1)]);
        assert_eq!(changes.added().flatten().collect::<Vec<_>>(), [2]);
    }

    /// Lists that are out of order have changes too, if not the fewest.
    #[test]
    fn unsorted_lists_are_followed_all_the_same() {
        let [a, b, c] = [rule(0, 100, 0), rule(1, 1000, 1), rule(2, 10, 2)];
        let orders = [
            [&a, &b, &c],
            [&a, &c, &b],
            [&b, &a, &c],
            [&b, &c, &a],
            [&c, &a, &b],
            [&c, &b, &a],
        ];
        for old in orders {
            let old = old.map(SimpEntry::clone);
            for new in orders {
                let new = new.map(SimpEntry::clone);
                let changes = RuleChanges::between(&old, new.iter()).unwrap();
                assert_eq!(changes.carry(&old, new_ones(&changes, &new)), new);
            }
        }
    }

    #[test]
    fn too_many_changes_are_not_followed() {
        let few = rules(10);
        let many = rules(10 + MOST_CHANGES);
        assert!(RuleChanges::between(&few, many.iter()).is_some());
        assert!(RuleChanges::between(&many, few.iter()).is_some());
        let more = rules(11 + MOST_CHANGES);
        assert!(RuleChanges::between(&few, more.iter()).is_none());
        assert!(RuleChanges::between(&more, few.iter()).is_none());
    }

    /// Something at positions that begin elsewhere. What stays is the very same list.
    #[test]
    fn positions_follow_the_run_they_are_in() {
        let old = rules(4);
        let new = [
            rule(0, 1000, 0),
            rule(1, 1000, 1),
            rule(3, 1000, 3),
            rule(9, 1000, 9),
        ];
        let changes = RuleChanges::between(&old, new.iter()).unwrap();
        let run = MovedRun {
            changes: &changes,
            from: 5,
            to: 7,
        };
        assert_eq!(run.positions(&[5, 7, 8], vec![10]), [7, 9, 10]);
        let list = Arc::new(vec![(5, 'a'), (7, 'b'), (8, 'c')]);
        let moved = run.with(&list, vec![(10, 'd')]);
        assert_eq!(*moved, [(7, 'a'), (9, 'c'), (10, 'd')]);
        let run = MovedRun { to: 5, ..run };
        let early = Arc::new(vec![(5, 'a'), (6, 'b')]);
        assert!(Arc::ptr_eq(&early, &run.with(&early, Vec::new())));
        assert_eq!(*run.with(&list, Vec::new()), [(5, 'a'), (7, 'c')]);
    }
}
