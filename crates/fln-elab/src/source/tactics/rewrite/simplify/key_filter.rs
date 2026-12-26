//! A first look at the rules under one head symbol, by the constants at the places of its
//! arguments.
//!
//! The library registers hundreds of rules at heads such as `Eq` and `HAdd.hAdd`, and most need a
//! constant at some place where a given application has another one. For each place and constant a
//! filter has the set of rules that accept it, one bit for each rule. The rules that accept an
//! application are the intersection of one set for each place. The filter keeps every rule that
//! [`SimpArgKey::admits`] accepts and leaves the last word to it.

use super::*;

/// Lists shorter than this are read through.
const WORTHWHILE: usize = 24;

/// Places looked at. The heads with many rules have fewer arguments.
const PLACES: usize = 8;

type Rows = Vec<u64>;

/// The rules whose key has at one place …
#[derive(Default)]
struct Place {
    /// … no requirement.
    open: Rows,
    /// … this constant, applied or not.
    named: FastMap<Name, Rows>,
    /// … `Not`, which is in `named` too.
    not: Rows,
    /// … anything else: a numeral, a binder or a sort.
    shaped: Rows,
}

pub(super) struct KeyFilter {
    rules: usize,
    places: Vec<Place>,
}

/// `Not p` and `p → False` have each other's keys.
fn is_not(name: &Name) -> bool {
    crate::is_spelled(name, &["Not"])
}

impl KeyFilter {
    /// The filter of the rules with these keys, if there are enough of them.
    pub(super) fn of(keys: &[&SimpKey]) -> Option<Self> {
        if keys.len() < WORTHWHILE {
            return None;
        }
        let words = keys.len().div_ceil(64);
        let width = keys.iter().map(|key| key.args.len()).max().unwrap_or(0);
        let places = (0..width.min(PLACES))
            .map(|place| {
                let mut sets = Place {
                    open: vec![0; words],
                    named: FastMap::default(),
                    not: Rows::new(),
                    shaped: vec![0; words],
                };
                for (rule, key) in keys.iter().enumerate() {
                    let set = match key.args.get(place) {
                        None | Some(SimpArgKey::Any) => &mut sets.open,
                        Some(SimpArgKey::Const(name) | SimpArgKey::App(name, _)) => sets
                            .named
                            .entry(name.clone())
                            .or_insert_with(|| vec![0; words]),
                        Some(_) => &mut sets.shaped,
                    };
                    set[rule / 64] |= 1 << (rule % 64);
                }
                let mut named = sets.named.iter();
                sets.not = named
                    .find(|(name, _)| is_not(name))
                    .map_or_else(|| vec![0; words], |(_, rows)| rows.clone());
                sets
            })
            .collect();
        Some(Self {
            rules: keys.len(),
            places,
        })
    }

    /// The rules, in order, that one of `applications` may satisfy.
    pub(super) fn matching(&self, applications: &[Vec<SimpArgKey>]) -> Vec<usize> {
        let words = self.rules.div_ceil(64);
        let mut found = vec![0_u64; words];
        for arguments in applications {
            let mut sets: [Option<[Option<&Rows>; 3]>; PLACES] = [None; PLACES];
            for ((place, argument), set) in self.places.iter().zip(arguments).zip(&mut sets) {
                *set = match argument {
                    SimpArgKey::Any => None,
                    SimpArgKey::Other => Some([Some(&place.open), None, None]),
                    SimpArgKey::Const(name) | SimpArgKey::App(name, _) => Some([
                        Some(&place.open),
                        place.named.get(name),
                        is_not(name).then_some(&place.shaped),
                    ]),
                    SimpArgKey::Arrow(_, _) | SimpArgKey::ArrowAny => {
                        Some([Some(&place.open), Some(&place.shaped), Some(&place.not)])
                    }
                    _ => Some([Some(&place.open), Some(&place.shaped), None]),
                };
            }
            for (word, found) in found.iter_mut().enumerate() {
                let accepted = sets.iter().flatten().fold(u64::MAX, |accepted, set| {
                    accepted & set.iter().flatten().fold(0, |any, rows| any | rows[word])
                });
                *found |= accepted;
            }
        }
        let mut rules = Vec::new();
        for (word, mut bits) in found.into_iter().enumerate() {
            while bits != 0 {
                rules.push(word * 64 + bits.trailing_zeros() as usize);
                bits &= bits - 1;
            }
        }
        while rules.last().is_some_and(|rule| *rule >= self.rules) {
            rules.pop();
        }
        rules
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn name(text: &str) -> Name {
        Name::from_components(text.split('.'))
    }

    /// Every kind of argument key, some below others.
    fn arguments() -> Vec<SimpArgKey> {
        use SimpArgKey::*;
        let lit = |value| Lit(fln_core::expr::NatLit::from_u64(value));
        let constant = |text| Const(name(text));
        vec![
            Any,
            constant("Nat"),
            constant("Not"),
            constant("False"),
            App(name("List"), vec![constant("Nat")]),
            App(name("List"), vec![Other]),
            App(name("Not"), vec![constant("Nat")]),
            App(name("Not"), vec![Any]),
            lit(0),
            lit(7),
            Lam,
            LamHead(name("Nat")),
            LamHead(name("List")),
            LamApp(name("List"), vec![constant("Nat")]),
            LamApp(name("List"), vec![lit(0)]),
            LamOther,
            Arrow(Box::new(constant("Nat")), Box::new(constant("False"))),
            Arrow(Box::new(Any), Box::new(lit(0))),
            ArrowAny,
            Sort,
            Other,
        ]
    }

    fn key(arity: usize, args: Vec<SimpArgKey>) -> SimpKey {
        SimpKey::new(name("f"), arity, args, false)
    }

    /// Whatever the exact test accepts is among the rules the filter leaves, in rule order.
    #[test]
    fn the_filter_keeps_every_rule_that_is_accepted() {
        let kinds = arguments();
        let mut keys = vec![key(0, Vec::new())];
        for first in &kinds {
            keys.push(key(2, vec![first.clone()]));
            for second in &kinds {
                keys.push(key(2, vec![first.clone(), second.clone()]));
            }
        }
        let filter = KeyFilter::of(&keys.iter().collect::<Vec<_>>()).unwrap();
        let accepted = |applications: &[Vec<SimpArgKey>]| -> Vec<usize> {
            (0..keys.len())
                .filter(|rule| SimpTargetIndex::admits_among(applications, &keys[*rule]))
                .collect()
        };
        let mut left_out = 0;
        for first in &kinds {
            for second in &kinds {
                let application = vec![first.clone(), second.clone()];
                for applications in [
                    vec![application.clone()],
                    vec![application, vec![SimpArgKey::Other, SimpArgKey::Sort]],
                ] {
                    let kept = filter.matching(&applications);
                    assert!(kept.is_sorted() && kept.iter().all(|rule| *rule < keys.len()));
                    let exact = accepted(&applications);
                    assert!(
                        exact.iter().all(|rule| kept.binary_search(rule).is_ok()),
                        "{applications:?}"
                    );
                    left_out += keys.len() - kept.len();
                }
            }
        }
        assert!(left_out > 0);
        // An application with fewer arguments than a key has places is not looked at there.
        assert!(!filter.matching(&[Vec::new()]).is_empty());
        assert!(filter.matching(&[]).is_empty());
    }

    #[test]
    fn a_constant_leaves_only_the_rules_that_accept_it() {
        let named = |text: &str| key(1, vec![SimpArgKey::Const(name(text))]);
        let mut keys: Vec<_> = (0..200).map(|n| named(&format!("c{n}"))).collect();
        keys.push(key(1, vec![SimpArgKey::Any]));
        let filter = KeyFilter::of(&keys.iter().collect::<Vec<_>>()).unwrap();
        let at = |argument| filter.matching(&[vec![argument]]);
        assert_eq!(at(SimpArgKey::Const(name("c130"))), [130, 200]);
        assert_eq!(at(SimpArgKey::Const(name("d"))), [200]);
        assert_eq!(at(SimpArgKey::Other), [200]);
        assert_eq!(at(SimpArgKey::Any).len(), 201);
        assert!(KeyFilter::of(&keys.iter().take(3).collect::<Vec<_>>()).is_none());
    }
}
