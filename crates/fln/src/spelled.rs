//! Names this crate spells out, and what they select, each built once.
use fln_core::name::{LeafView, Name};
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

/// Whether `requested` is [`name`] of `label`. Nearly always the last component tells.
pub(crate) fn is(requested: &Name, label: &str) -> bool {
    let (mut at, mut left) = (requested, Some(label));
    while let Some(label) = left {
        let (before, last) = match label.rsplit_once('.') {
            Some((before, last)) => (Some(before), last),
            None => (None, label),
        };
        let (LeafView::Str(component), Some(parent)) = (at.leaf_view(), at.parent_ref()) else {
            return false;
        };
        if component != last {
            return false;
        }
        (at, left) = (parent, before);
    }
    at.is_anonymous()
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
    fn a_name_is_the_label_it_was_made_from_and_no_other() {
        let labels = [
            "Nat",
            "Nat.add",
            "Int.add",
            "a.Nat.add",
            "a..b",
            "a.b",
            "",
            ".",
            "é.x1",
        ];
        for label in labels {
            for other in labels {
                assert_eq!(
                    is(&name(label), other),
                    label == other,
                    "{label:?} {other:?}"
                );
            }
            assert!(!is(&Name::anonymous(), label), "{label:?}");
            assert!(!is(&Name::num(name(label), 1), label), "{label:?}");
        }
        // One component with a dot in it is not two components.
        assert!(!is(&Name::str(Name::anonymous(), "Nat.add"), "Nat.add"));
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
