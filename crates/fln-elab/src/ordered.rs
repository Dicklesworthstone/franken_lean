//! Sorted maps whose copies share their entries, and the difference of two such maps.
//!
//! A table read from an environment journal holds every row of every import, and a command adds a
//! row or two. With these maps the table after the command costs those rows alone: a copy is one
//! pointer, a change rebuilds the path to its entry, and [`OrdMap::changes`] passes over what two
//! copies still share. A view of such a table is kept up to date from the changes in the same way
//! ([`OrdMap::projected`]).
//!
//! The entries are in the order of their keys' places ([`Place`]), and then of the keys. For names
//! that is the order of their hashes, as in the pin's `NameMap`: a lookup compares numbers that lie
//! side by side, and reads a name only to confirm it. The order depends on the entries alone. Where
//! someone sees it, [`OrdMap::in_key_order`] gives the order of a `BTreeMap`.

use fln_core::name::Name;
use std::cmp::Ordering;
use std::sync::Arc;

/// The most entries of a leaf, and the most children of a branch.
const WIDTH: usize = 16;

/// A key with a number to sort it by. Equal keys have equal places.
pub trait Place: Ord {
    fn place(&self) -> u64;
}

impl Place for Name {
    fn place(&self) -> u64 {
        self.hash()
    }
}

/// The entries of a table by the numbers of their rows are in the order of the rows.
impl Place for usize {
    fn place(&self) -> u64 {
        *self as u64
    }
}

/// Few names are in many scopes, so the name's place is enough.
impl Place for (Name, Option<Name>) {
    fn place(&self) -> u64 {
        self.0.hash()
    }
}

/// A name with one or two flags beside it.
impl Place for (Name, bool) {
    fn place(&self) -> u64 {
        self.0.hash()
    }
}

impl Place for (Name, bool, bool) {
    fn place(&self) -> u64 {
        self.0.hash()
    }
}

/// Up to `WIDTH` items sorted by place and key, their places apart from them. One more may be
/// there until the node is split.
#[derive(Clone)]
struct Row<K, T> {
    places: [u64; WIDTH + 1],
    items: Vec<(K, T)>,
}

impl<K, T> Row<K, T> {
    fn places(&self) -> &[u64] {
        &self.places[..self.items.len()]
    }
}

impl<K: Place, T> Row<K, T> {
    /// `items` are in order.
    fn new(items: Vec<(K, T)>) -> Self {
        let mut places = [0; WIDTH + 1];
        for (place, (key, _)) in places.iter_mut().zip(&items) {
            *place = key.place();
        }
        Self { places, items }
    }

    /// How the item at `at`, whose place is `place`, stands to `key`.
    fn compare(&self, at: usize, place: u64, key: &K) -> Ordering {
        let there = self.places[at].cmp(&place);
        there.then_with(|| self.items[at].0.cmp(key))
    }

    /// Where `key` is, or where it belongs.
    fn find(&self, place: u64, key: &K) -> Result<usize, usize> {
        let mut at = self.places().partition_point(|held| *held < place);
        while at < self.items.len() {
            match self.compare(at, place, key) {
                Ordering::Less => at += 1,
                Ordering::Equal => return Ok(at),
                Ordering::Greater => break,
            }
        }
        Err(at)
    }

    /// The child that holds `key`, if any does.
    fn child_of(&self, place: u64, key: &K) -> usize {
        match self.find(place, key) {
            Ok(at) => at,
            Err(at) => at.saturating_sub(1),
        }
    }

    fn insert(&mut self, at: usize, place: u64, item: (K, T)) {
        self.places.copy_within(at..self.items.len(), at + 1);
        self.places[at] = place;
        self.items.insert(at, item);
    }

    fn remove(&mut self, at: usize) -> T {
        self.places.copy_within(at + 1..self.items.len(), at);
        self.items.remove(at).1
    }

    /// Keep the items before `at`, and answer with the others.
    fn split_off(&mut self, at: usize) -> Self {
        let mut places = [0; WIDTH + 1];
        let moved = &self.places()[at..];
        places[..moved.len()].copy_from_slice(moved);
        Self {
            places,
            items: self.items.split_off(at),
        }
    }
}

#[derive(Clone)]
enum Node<K, V> {
    Leaf(Row<K, V>),
    /// Each child with a key that no key in it precedes and every key before it does.
    Branch(Row<K, Arc<Node<K, V>>>),
}

/// A sorted map. See the module.
#[derive(Clone)]
pub struct OrdMap<K, V> {
    root: Option<Arc<Node<K, V>>>,
    len: usize,
}

/// A sorted set whose copies share their members.
#[derive(Clone)]
pub struct OrdSet<K>(OrdMap<K, ()>);

/// A node under a branch, with its key there.
type Child<K, V> = (K, Arc<Node<K, V>>);
type Split<K, V> = Option<Child<K, V>>;

fn insert_into<K: Place + Clone, V: Clone>(
    node: &mut Arc<Node<K, V>>,
    place: u64,
    key: K,
    value: V,
) -> (Option<V>, Split<K, V>) {
    match Arc::make_mut(node) {
        Node::Leaf(entries) => match entries.find(place, &key) {
            Ok(at) => (
                Some(std::mem::replace(&mut entries.items[at].1, value)),
                None,
            ),
            Err(at) => {
                entries.insert(at, place, (key, value));
                let len = entries.items.len();
                if len <= WIDTH {
                    return (None, None);
                }
                // A key after every other one is the usual case when a map is filled in order:
                // leave a full leaf behind it.
                let half = if at + 1 == len { at } else { WIDTH / 2 };
                let right = entries.split_off(half);
                let bound = right.items[0].0.clone();
                (None, Some((bound, Arc::new(Node::Leaf(right)))))
            }
        },
        Node::Branch(children) => {
            let at = children.child_of(place, &key);
            if children.compare(at, place, &key) == Ordering::Greater {
                children.places[at] = place;
                children.items[at].0 = key.clone();
            }
            let (before, split) = insert_into(&mut children.items[at].1, place, key, value);
            let Some(right) = split else {
                return (before, None);
            };
            children.insert(at + 1, right.0.place(), right);
            let len = children.items.len();
            if len <= WIDTH {
                return (before, None);
            }
            let half = if at + 2 == len { at + 1 } else { WIDTH / 2 };
            let right = children.split_off(half);
            let bound = right.items[0].0.clone();
            (before, Some((bound, Arc::new(Node::Branch(right)))))
        }
    }
}

/// Take a key that is there out of `node`, and say whether that left it empty.
fn remove_from<K: Place + Clone, V: Clone>(
    node: &mut Arc<Node<K, V>>,
    place: u64,
    key: &K,
) -> (Option<V>, bool) {
    match Arc::make_mut(node) {
        Node::Leaf(entries) => {
            let at = entries.find(place, key).ok();
            let removed = at.map(|at| entries.remove(at));
            (removed, entries.items.is_empty())
        }
        Node::Branch(children) => {
            let at = children.child_of(place, key);
            let (removed, empty) = remove_from(&mut children.items[at].1, place, key);
            if empty {
                children.remove(at);
            }
            (removed, children.items.is_empty())
        }
    }
}

impl<K, V> Default for OrdMap<K, V> {
    fn default() -> Self {
        Self { root: None, len: 0 }
    }
}

impl<K, V> OrdMap<K, V> {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn iter(&self) -> Iter<'_, K, V> {
        let mut iter = Iter {
            branches: Vec::new(),
            entries: [].iter(),
            left: self.len,
        };
        if let Some(root) = &self.root {
            iter.enter(root);
        }
        iter
    }

    pub fn keys(&self) -> impl Iterator<Item = &K> {
        self.iter().map(|(key, _)| key)
    }

    pub fn values(&self) -> impl Iterator<Item = &V> {
        self.iter().map(|(_, value)| value)
    }
}

impl<K: Place, V> OrdMap<K, V> {
    pub fn get(&self, key: &K) -> Option<&V> {
        let place = key.place();
        let mut node = self.root.as_ref()?;
        loop {
            match node.as_ref() {
                Node::Leaf(entries) => {
                    let at = entries.find(place, key).ok()?;
                    return Some(&entries.items[at].1);
                }
                Node::Branch(children) => {
                    node = &children.items[children.child_of(place, key)].1;
                }
            }
        }
    }

    /// The entries as a `BTreeMap` gives them.
    pub fn in_key_order(&self) -> Vec<(&K, &V)> {
        let mut entries: Vec<_> = self.iter().collect();
        entries.sort_unstable_by_key(|(key, _)| *key);
        entries
    }

    pub fn contains_key(&self, key: &K) -> bool {
        self.get(key).is_some()
    }

    /// The keys whose values differ between `earlier` and `self`, in order, each with its value in
    /// `earlier` and in `self`. What the two maps share is passed over without being read.
    pub fn changes<'a>(&'a self, earlier: &'a Self) -> Changes<'a, K, V> {
        Changes {
            old: Cursor::new(earlier),
            new: Cursor::new(self),
        }
    }
}

impl<K: Place + Clone, V: Clone> OrdMap<K, V> {
    /// Bind `key` to `value`. Answers with the value it had.
    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        let Some(root) = &mut self.root else {
            self.root = Some(Arc::new(Node::Leaf(Row::new(vec![(key, value)]))));
            self.len = 1;
            return None;
        };
        let (before, split) = insert_into(root, key.place(), key, value);
        if let Some((bound, right)) = split {
            let left = Arc::clone(root);
            let first = match left.as_ref() {
                Node::Leaf(entries) => entries.items[0].0.clone(),
                Node::Branch(children) => children.items[0].0.clone(),
            };
            let halves = Row::new(vec![(first, left), (bound, right)]);
            *root = Arc::new(Node::Branch(halves));
        }
        self.len += usize::from(before.is_none());
        before
    }

    /// Take `key` out. Answers with the value it had.
    pub fn remove(&mut self, key: &K) -> Option<V> {
        if !self.contains_key(key) {
            return None;
        }
        let root = self.root.as_mut()?;
        let (removed, empty) = remove_from(root, key.place(), key);
        if empty {
            self.root = None;
        } else {
            while let Node::Branch(children) = root.as_ref()
                && let [(_, only)] = children.items.as_slice()
            {
                let only = Arc::clone(only);
                *root = only;
            }
        }
        self.len -= usize::from(removed.is_some());
        removed
    }

    pub fn get_mut(&mut self, key: &K) -> Option<&mut V> {
        // Look first: a miss must not copy the path.
        if !self.contains_key(key) {
            return None;
        }
        let place = key.place();
        let mut node = self.root.as_mut()?;
        loop {
            match Arc::make_mut(node) {
                Node::Leaf(entries) => {
                    let at = entries.find(place, key).ok()?;
                    return Some(&mut entries.items[at].1);
                }
                Node::Branch(children) => {
                    let at = children.child_of(place, key);
                    node = &mut children.items[at].1;
                }
            }
        }
    }

    /// The value of `key`, which becomes the default one if it has none.
    pub fn or_default(&mut self, key: K) -> &mut V
    where
        V: Default,
    {
        if !self.contains_key(&key) {
            self.insert(key.clone(), V::default());
        }
        self.get_mut(&key).expect("the key was just bound")
    }

    /// What this map projects to, given what `earlier` projected to. `project` answers for one
    /// entry alone, so only the entries that changed are asked about.
    #[must_use]
    pub fn projected<W: Clone>(
        &self,
        earlier: &Self,
        before: &OrdMap<K, W>,
        mut project: impl FnMut(&K, &V) -> Option<W>,
    ) -> OrdMap<K, W>
    where
        V: PartialEq,
    {
        if earlier.is_empty() {
            return self
                .iter()
                .filter_map(|(key, value)| Some((key.clone(), project(key, value)?)))
                .collect();
        }
        let mut out = before.clone();
        for (key, _, new) in self.changes(earlier) {
            match new.and_then(|value| project(key, value)) {
                Some(value) => {
                    out.insert(key.clone(), value);
                }
                None => {
                    out.remove(key);
                }
            }
        }
        out
    }
}

impl<K: Place + Clone, V: Clone> FromIterator<(K, V)> for OrdMap<K, V> {
    /// As for a `BTreeMap`, the last value given for a key stays.
    fn from_iter<I: IntoIterator<Item = (K, V)>>(entries: I) -> Self {
        let mut entries: Vec<(K, V)> = entries.into_iter().collect();
        let order = |a: &K, b: &K| a.place().cmp(&b.place()).then_with(|| a.cmp(b));
        // Of one key's entries the last given comes first, and the others go.
        entries.reverse();
        entries.sort_by(|(a, _), (b, _)| order(a, b));
        entries.dedup_by(|(later, _), (kept, _)| order(later, kept).is_eq());
        let len = entries.len();
        // Leave room in each node, or the first insertion into it would split it.
        const FILL: usize = WIDTH * 3 / 4;
        let mut level: Vec<Child<K, V>> = Vec::with_capacity(len.div_ceil(FILL));
        let mut entries = entries.into_iter().peekable();
        while entries.peek().is_some() {
            let leaf: Vec<(K, V)> = entries.by_ref().take(FILL).collect();
            level.push((leaf[0].0.clone(), Arc::new(Node::Leaf(Row::new(leaf)))));
        }
        while level.len() > 1 {
            let mut children = level.into_iter().peekable();
            let mut above = Vec::new();
            while children.peek().is_some() {
                let branch: Vec<_> = children.by_ref().take(FILL).collect();
                let bound = branch[0].0.clone();
                above.push((bound, Arc::new(Node::Branch(Row::new(branch)))));
            }
            level = above;
        }
        Self {
            root: level.pop().map(|(_, root)| root),
            len,
        }
    }
}

impl<K: Place, V: PartialEq> PartialEq for OrdMap<K, V> {
    fn eq(&self, other: &Self) -> bool {
        self.len == other.len && self.changes(other).next().is_none()
    }
}
impl<K: Place, V: Eq> Eq for OrdMap<K, V> {}

impl<K: std::fmt::Debug, V: std::fmt::Debug> std::fmt::Debug for OrdMap<K, V> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

impl<'a, K, V> IntoIterator for &'a OrdMap<K, V> {
    type Item = (&'a K, &'a V);
    type IntoIter = Iter<'a, K, V>;
    fn into_iter(self) -> Iter<'a, K, V> {
        self.iter()
    }
}

/// The entries of an [`OrdMap`], in its order.
pub struct Iter<'a, K, V> {
    branches: Vec<std::slice::Iter<'a, Child<K, V>>>,
    entries: std::slice::Iter<'a, (K, V)>,
    left: usize,
}

impl<'a, K, V> Iter<'a, K, V> {
    fn enter(&mut self, mut node: &'a Arc<Node<K, V>>) {
        loop {
            match node.as_ref() {
                Node::Leaf(entries) => {
                    self.entries = entries.items.iter();
                    return;
                }
                Node::Branch(children) => {
                    let mut children = children.items.iter();
                    let Some((_, first)) = children.next() else {
                        return;
                    };
                    self.branches.push(children);
                    node = first;
                }
            }
        }
    }
}

impl<'a, K, V> Iterator for Iter<'a, K, V> {
    type Item = (&'a K, &'a V);

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            if let Some((key, value)) = self.entries.next() {
                self.left -= 1;
                return Some((key, value));
            }
            match self.branches.last_mut()?.next() {
                Some((_, child)) => self.enter(child),
                None => {
                    self.branches.pop();
                }
            }
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.left, Some(self.left))
    }
}
impl<K, V> ExactSizeIterator for Iter<'_, K, V> {}

/// A place in a map: the entries of the leaf it is in, then the subtrees after that leaf, the next
/// one last. Each subtree comes with its height.
struct Cursor<'a, K, V> {
    entries: &'a [(K, V)],
    /// The places of `entries`.
    places: &'a [u64],
    after: Vec<(&'a Arc<Node<K, V>>, usize)>,
}

impl<'a, K, V> Cursor<'a, K, V> {
    fn new(map: &'a OrdMap<K, V>) -> Self {
        let mut after = Vec::new();
        if let Some(root) = &map.root {
            let mut height = 0;
            let mut node = root;
            while let Node::Branch(children) = node.as_ref() {
                height += 1;
                node = &children.items[0].1;
            }
            after.push((root, height));
        }
        Self {
            entries: &[],
            places: &[],
            after,
        }
    }

    /// Go into the next subtree. Answers whether there was one.
    fn descend(&mut self) -> bool {
        let Some((node, height)) = self.after.pop() else {
            return false;
        };
        match node.as_ref() {
            Node::Leaf(entries) => {
                self.entries = &entries.items;
                self.places = entries.places();
            }
            Node::Branch(children) => {
                let children = children.items.iter().rev();
                self.after
                    .extend(children.map(|(_, child)| (child, height - 1)));
            }
        }
        true
    }

    /// The place and the key it is at.
    fn key(&self) -> Option<(u64, &'a K)> {
        Some((*self.places.first()?, &self.entries.first()?.0))
    }

    fn step(&mut self) -> (&'a K, &'a V) {
        let (first, rest) = self.entries.split_first().expect("a cursor at an entry");
        self.entries = rest;
        self.places = &self.places[1..];
        (&first.0, &first.1)
    }
}

/// What [`OrdMap::changes`] answers.
pub struct Changes<'a, K, V> {
    old: Cursor<'a, K, V>,
    new: Cursor<'a, K, V>,
}

impl<'a, K: Place, V: PartialEq> Iterator for Changes<'a, K, V> {
    type Item = (&'a K, Option<&'a V>, Option<&'a V>);

    fn next(&mut self) -> Option<Self::Item> {
        let (old, new) = (&mut self.old, &mut self.new);
        loop {
            match (old.key(), new.key()) {
                (None, None) => match (old.after.last(), new.after.last()) {
                    (None, None) => return None,
                    // Both maps go on with the very same subtree.
                    (Some((a, _)), Some((b, _))) if Arc::ptr_eq(a, b) => {
                        old.after.pop();
                        new.after.pop();
                    }
                    (Some((_, a)), Some((_, b))) if a != b => {
                        if a > b {
                            old.descend();
                        } else {
                            new.descend();
                        }
                    }
                    _ => {
                        old.descend();
                        new.descend();
                    }
                },
                (Some(_), None) => {
                    if !new.descend() {
                        let (key, value) = old.step();
                        return Some((key, Some(value), None));
                    }
                }
                (None, Some(_)) => {
                    if !old.descend() {
                        let (key, value) = new.step();
                        return Some((key, None, Some(value)));
                    }
                }
                (Some(a), Some(b)) => match a.cmp(&b) {
                    Ordering::Less => {
                        let (key, value) = old.step();
                        return Some((key, Some(value), None));
                    }
                    Ordering::Greater => {
                        let (key, value) = new.step();
                        return Some((key, None, Some(value)));
                    }
                    Ordering::Equal => {
                        let (_, before) = old.step();
                        let (key, after) = new.step();
                        if before != after {
                            return Some((key, Some(before), Some(after)));
                        }
                    }
                },
            }
        }
    }
}

impl<K> Default for OrdSet<K> {
    fn default() -> Self {
        Self(OrdMap::default())
    }
}

impl<K> OrdSet<K> {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn iter(&self) -> impl Iterator<Item = &K> {
        self.0.keys()
    }
}

impl<K: Place> OrdSet<K> {
    pub fn contains(&self, key: &K) -> bool {
        self.0.contains_key(key)
    }

    /// The members as a `BTreeSet` gives them.
    pub fn in_key_order(&self) -> impl Iterator<Item = &K> {
        self.0.in_key_order().into_iter().map(|(key, ())| key)
    }

    /// The members that only one of `earlier` and `self` has, in order.
    pub fn changes<'a>(&'a self, earlier: &'a Self) -> impl Iterator<Item = &'a K> {
        self.0.changes(&earlier.0).map(|(key, _, _)| key)
    }
}

impl<K: Place + Clone> OrdSet<K> {
    /// Answers whether `key` is new.
    pub fn insert(&mut self, key: K) -> bool {
        !self.contains(&key) && self.0.insert(key, ()).is_none()
    }

    /// Answers whether `key` was there.
    pub fn remove(&mut self, key: &K) -> bool {
        self.0.remove(key).is_some()
    }

    /// The members that `keep` keeps, given what it kept of `earlier`. See [`OrdMap::projected`].
    #[must_use]
    pub fn projected(
        &self,
        earlier: &Self,
        before: &Self,
        mut keep: impl FnMut(&K) -> bool,
    ) -> Self {
        Self(
            self.0
                .projected(&earlier.0, &before.0, |key, ()| keep(key).then_some(())),
        )
    }
}

impl<'a, K> IntoIterator for &'a OrdSet<K> {
    type Item = &'a K;
    type IntoIter = std::iter::Map<Iter<'a, K, ()>, fn((&'a K, &'a ())) -> &'a K>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.iter().map(|(key, ())| key)
    }
}

impl<K: Place + Clone> FromIterator<K> for OrdSet<K> {
    fn from_iter<I: IntoIterator<Item = K>>(members: I) -> Self {
        Self(members.into_iter().map(|key| (key, ())).collect())
    }
}

impl<K: Place> PartialEq for OrdSet<K> {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}
impl<K: Place> Eq for OrdSet<K> {}

impl<K: std::fmt::Debug> std::fmt::Debug for OrdSet<K> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_set().entries(self.iter()).finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    impl Place for u64 {
        fn place(&self) -> u64 {
            *self
        }
    }

    /// The number `.1` at the place `.0`.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
    struct At(u64, u64);
    impl Place for At {
        fn place(&self) -> u64 {
            self.0
        }
    }

    /// A fixed sequence of numbers without a pattern (xorshift).
    struct Numbers(u64);
    impl Numbers {
        fn below(&mut self, bound: u64) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0 % bound
        }
    }

    /// The order, the bounds and the widths that lookups rest on, and equal heights.
    fn check<K: Place + Copy, V>(map: &OrdMap<K, V>) {
        fn row<K: Place, T>(row: &Row<K, T>) {
            assert!(!row.items.is_empty() && row.items.len() <= WIDTH);
            assert!(row.items.is_sorted_by(|a, b| a.0 < b.0));
            let places = row.items.iter().map(|(key, _)| key.place());
            assert!(places.eq(row.places().iter().copied()));
        }
        fn height<K: Place + Copy, V>(node: &Node<K, V>, from: Option<K>, to: Option<K>) -> usize {
            let inside =
                |key: K| from.is_none_or(|from| from <= key) && to.is_none_or(|to| key < to);
            match node {
                Node::Leaf(entries) => {
                    row(entries);
                    assert!(entries.items.iter().all(|(key, _)| inside(*key)));
                    0
                }
                Node::Branch(children) => {
                    row(children);
                    let children = &children.items;
                    let mut heights = children.iter().enumerate().map(|(at, (bound, child))| {
                        assert!(inside(*bound));
                        let next = children.get(at + 1).map(|(bound, _)| *bound).or(to);
                        height(child, Some(*bound), next)
                    });
                    let first = heights.next().unwrap();
                    assert!(heights.all(|other| other == first));
                    first + 1
                }
            }
        }
        if let Some(root) = &map.root {
            height(root, None, None);
        }
        assert_eq!(map.iter().count(), map.len());
        assert_eq!(map.is_empty(), map.root.is_none());
    }

    fn same(map: &OrdMap<At, u64>, model: &BTreeMap<At, u64>) {
        assert!(map.in_key_order().into_iter().eq(model.iter()));
        assert!(map.iter().eq(model.iter()));
        assert_eq!(map.len(), model.len());
        assert_eq!(map.iter().size_hint(), (model.len(), Some(model.len())));
    }

    #[test]
    fn it_answers_as_a_btreemap_and_no_copy_sees_a_later_change() {
        // As many places as keys, a few keys at each place, and one place for all.
        for (seed, keys, places) in [
            (1, 40, 40),
            (2, 400, 400),
            (3, 4_000, 4_000),
            (4, 400, 90),
            (5, 4_000, 7),
            (6, 300, 1),
        ] {
            let named = |number: u64| At(number % places, number);
            let mut numbers = Numbers(0x9e37_79b9_7f4a_7c15 ^ seed);
            let mut map = OrdMap::new();
            let mut model = BTreeMap::new();
            let mut kept: Vec<(OrdMap<At, u64>, BTreeMap<At, u64>)> = Vec::new();
            for step in 0..6_000u64 {
                let key = named(numbers.below(keys));
                // Grow, shrink almost to nothing, and grow again.
                let shrink = (2_000..4_000).contains(&step);
                match numbers.below(8) {
                    0..=4 if !shrink => assert_eq!(map.insert(key, step), model.insert(key, step)),
                    5 => {
                        let held = map.get_mut(&key).map(|value| {
                            *value += 1;
                            *value
                        });
                        let expected = model.get_mut(&key).map(|value| {
                            *value += 1;
                            *value
                        });
                        assert_eq!(held, expected);
                    }
                    6 => {
                        *map.or_default(key) += 3;
                        *model.entry(key).or_default() += 3;
                    }
                    _ => assert_eq!(map.remove(&key), model.remove(&key)),
                }
                assert_eq!(map.get(&key), model.get(&key));
                if step % 97 == 0 {
                    check(&map);
                    same(&map, &model);
                    kept.push((map.clone(), model.clone()));
                }
            }
            for (map, model) in &kept {
                same(map, model);
            }
            // Any two of the copies differ in what their models differ in, in both directions.
            for (a, b) in [(0, 1), (3, 4), (1, 60), (20, 41), (41, 20), (5, 5)] {
                let ((old, old_model), (new, new_model)) = (&kept[a], &kept[b]);
                let mut expected: Vec<_> = (0..keys)
                    .map(named)
                    .filter(|key| old_model.get(key) != new_model.get(key))
                    .collect();
                expected.sort();
                let found: Vec<_> = new.changes(old).collect();
                assert!(found.iter().map(|(key, ..)| **key).eq(expected));
                for (key, before, after) in found {
                    assert_eq!(before, old_model.get(key));
                    assert_eq!(after, new_model.get(key));
                }
                assert_eq!(old == new, old_model == new_model);
                // The view kept up to date from the changes is the view of the whole map.
                let view = |key: &At, value: &u64| (value % 3 != 0).then_some(key.1 + value);
                let empty = OrdMap::new();
                let fresh = new.projected(&empty, &OrdMap::new(), view);
                let before = old.projected(&empty, &OrdMap::new(), view);
                assert_eq!(new.projected(old, &before, view), fresh);
                check(&fresh);
            }
        }
    }

    #[test]
    fn a_change_reads_its_own_path_and_not_the_rest() {
        /// A value that counts how often one of its kind is compared.
        #[derive(Clone, Debug)]
        struct Counted<'a>(u64, &'a std::cell::Cell<usize>);
        impl PartialEq for Counted<'_> {
            fn eq(&self, other: &Self) -> bool {
                self.1.set(self.1.get() + 1);
                self.0 == other.0
            }
        }
        let compared = std::cell::Cell::new(0);
        let map: OrdMap<u64, Counted> = (0..50_000)
            .map(|key| (key * 2, Counted(key, &compared)))
            .collect();
        let mut next = map.clone();
        next.insert(40_001, Counted(7, &compared));
        next.insert(99_999_999, Counted(8, &compared));
        next.remove(&20_000);
        let changed: Vec<u64> = next.changes(&map).map(|(key, ..)| *key).collect();
        assert_eq!(changed, [20_000, 40_001, 99_999_999]);
        assert!(compared.get() <= 4 * WIDTH, "{}", compared.get());
    }

    #[test]
    fn it_is_built_the_same_from_sorted_and_unsorted_entries() {
        for len in [0, 1, 11, 12, 13, 16, 17, 144, 145, 2_500] {
            let sorted: OrdMap<u64, u64> = (0..len).map(|key| (key, key)).collect();
            check(&sorted);
            // The last value of a key stays.
            let unsorted: OrdMap<u64, u64> = (0..len)
                .map(|key| (key, 0))
                .chain((0..len).rev().map(|key| (key, key)))
                .collect();
            check(&unsorted);
            assert_eq!(sorted, unsorted);
            let mut appended = OrdMap::new();
            for key in 0..len {
                appended.insert(key, key);
            }
            check(&appended);
            assert_eq!(sorted, appended);
        }
        let set: OrdSet<u64> = [3, 1, 2, 3].into_iter().collect();
        assert!(set.iter().eq(&[1, 2, 3]));
        let mut more = set.clone();
        assert!(!more.insert(2) && more.insert(9) && more.remove(&1) && !more.remove(&1));
        assert!(more.changes(&set).eq(&[1, 9]));
        assert_ne!(more, set);
        let odd = |key: &u64| key % 2 == 1;
        let before = set.projected(&OrdSet::new(), &OrdSet::new(), odd);
        assert!(more.projected(&set, &before, odd).iter().eq(&[3, 9]));
    }
}
