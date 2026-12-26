//! Names this crate spells out, and what they select, each built once.
use fln_core::name::Name;
use std::cell::RefCell;
use std::collections::HashMap;
use std::sync::OnceLock;

/// How many spellings a thread keeps. The ones in the source are far fewer; a caller that spells
/// names it read somewhere cannot make the table grow without end.
const KEPT: usize = 4_096;

/// The name whose components `label` lists between dots.
pub(crate) fn name(label: &str) -> Name {
    thread_local! {
        static KNOWN: RefCell<HashMap<Box<str>, Name>> = RefCell::new(HashMap::new());
    }
    KNOWN.with_borrow_mut(|known| {
        if let Some(name) = known.get(label) {
            return name.clone();
        }
        let name = Name::from_components(label.split('.'));
        if known.len() < KEPT {
            known.insert(label.into(), name.clone());
        }
        name
    })
}

/// Which item of a fixed list has a given name.
pub(crate) struct Named<T>(OnceLock<HashMap<Name, T>>);

impl<T: Copy> Named<T> {
    pub(crate) const fn new() -> Self {
        Self(OnceLock::new())
    }

    /// The first of `all` whose name is `requested`. Every call gives the same list and names.
    pub(crate) fn find(&self, requested: &Name, all: &[T], name: impl Fn(T) -> Name) -> Option<T> {
        let named = self.0.get_or_init(|| {
            let mut named = HashMap::new();
            for item in all {
                named.entry(name(*item)).or_insert(*item);
            }
            named
        });
        named.get(requested).copied()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_kept_name_is_the_one_its_components_make() {
        for label in ["Nat", "String.Pos.Raw.get?", "a..b", "", "é.x1"] {
            let built = Name::from_components(label.split('.'));
            assert_eq!(name(label), built);
            assert_eq!(name(label), built);
        }
    }

    #[test]
    fn the_first_item_of_a_name_is_selected() {
        let named = Named::new();
        let all = [(1, "a.b"), (2, "c"), (3, "c")];
        let find = |label: &str| named.find(&name(label), &all, |item: (u8, &str)| name(item.1));
        assert_eq!(find("c"), Some(all[1]));
        assert_eq!(find("a.b"), Some(all[0]));
        assert_eq!(find("a"), None);
    }
}
