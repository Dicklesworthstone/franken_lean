//! Tables decoded from environment journals, kept between the commands of a file.
//!
//! A command that asks for a table such as "every registered structure" used to decode and
//! validate the whole journal, imported modules included, although a command rarely adds a row.
use fln_core::name::Name;
use fln_env::environment::Environment;
use std::collections::BTreeSet;
use std::sync::Arc;

/// How many tables are kept. A command tries its registrations on a branch before it publishes
/// them, so the table before the last one is asked for again.
const KEPT: usize = 4;

/// The last tables decoded, each with the environment it was decoded in and the names its rows
/// mention that were not visible there.
///
/// A table holds in every environment that only adds declarations to that one, leaves
/// `journals` alone and still declares none of the hidden names: a row was validated against
/// admitted declarations, and an admitted declaration never changes. The anchor stays where it
/// was, so abandoned branches and re-elaborated suffixes of a file find it too.
#[derive(Clone)]
pub(crate) struct JournalMemo<T> {
    /// The one used last is at the end.
    kept: Vec<Kept<T>>,
}

#[derive(Clone)]
struct Kept<T> {
    anchor: Environment,
    hidden: Arc<BTreeSet<Name>>,
    table: T,
}

/// The table of an environment whose journals went on: what the rows after `rows` are added to.
pub(crate) struct Prefix<T, const N: usize> {
    /// How many rows of each journal the table holds.
    pub(crate) rows: [usize; N],
    pub(crate) hidden: Arc<BTreeSet<Name>>,
    pub(crate) table: T,
}

impl<T: Clone> JournalMemo<T> {
    pub(crate) const fn new() -> Self {
        Self { kept: Vec::new() }
    }

    pub(crate) fn get(&mut self, env: &Environment, journals: &[&Name]) -> Option<T> {
        let at = self.kept.iter().rposition(|kept| {
            env.preserves_extensions_from(&kept.anchor, journals)
                && env.hidden_names_still_absent(&kept.anchor, &kept.hidden)
        })?;
        self.kept[at..].rotate_left(1);
        self.kept.last().map(|kept| kept.table.clone())
    }

    /// The table that holds the most rows of `env`'s `journals`, if its rows are the first ones
    /// there and still mean the same.
    pub(crate) fn prefix<const N: usize>(
        &self,
        env: &Environment,
        journals: [&Name; N],
    ) -> Option<Prefix<T, N>> {
        let prefixes = self.kept.iter().filter_map(|kept| {
            if !env.preserves_extensions_from(&kept.anchor, &[])
                || !env.hidden_names_still_absent(&kept.anchor, &kept.hidden)
            {
                return None;
            }
            let mut rows = [0; N];
            for (rows, journal) in rows.iter_mut().zip(journals) {
                let Some(old) = kept.anchor.extension(journal) else {
                    continue;
                };
                let new = env.extension(journal)?;
                if old.descriptor != new.descriptor
                    || old.len() > new.len()
                    || !new.shares_structural_prefix(old)
                {
                    return None;
                }
                *rows = old.len();
            }
            Some((rows, kept))
        });
        let (rows, kept) = prefixes.max_by_key(|(rows, _)| rows.iter().sum::<usize>())?;
        Some(Prefix {
            rows,
            hidden: Arc::clone(&kept.hidden),
            table: kept.table.clone(),
        })
    }

    pub(crate) fn set(&mut self, env: &Environment, hidden: Arc<BTreeSet<Name>>, table: T) {
        if self.kept.len() == KEPT {
            self.kept.remove(0);
        }
        self.kept.push(Kept {
            anchor: env.clone(),
            hidden,
            table,
        });
    }
}

/// How the tests of tables that go on from earlier ones make their histories.
#[cfg(test)]
pub(crate) mod testing {
    use super::*;

    /// What a thread without earlier tables reads.
    pub(crate) fn anew<T: Send>(read: impl FnOnce() -> T + Send) -> T {
        std::thread::scope(|scope| scope.spawn(read).join().unwrap())
    }

    /// Numbers below the one asked with, the same ones in every run.
    pub(crate) fn random() -> impl FnMut(usize) -> usize {
        let mut state = 0x9e37_79b9_7f4a_7c15_u64;
        move |below| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            (state % below as u64) as usize
        }
    }

    /// What an import of `complete` shows: every row of `journals`, but only the declarations
    /// that `shown` accepts.
    pub(crate) fn exposed(
        complete: &Environment,
        journals: &[Name],
        shown: impl Fn(&Name) -> bool,
    ) -> Environment {
        let mut env = Environment::new();
        for name in complete.constant_names().filter(|name| shown(name)) {
            env = env.with_entry(complete.entry(name).unwrap()).unwrap();
        }
        for journal in journals {
            let Some(rows) = complete.extension(journal) else {
                continue;
            };
            env = env.register_extension(rows.descriptor.clone()).unwrap();
            for row in rows.entries() {
                let payload = Arc::clone(&row.payload);
                env = env.push_extension_entry(journal, payload).unwrap();
            }
        }
        env.with_imported_metadata_validation(complete)
    }
}

#[cfg(test)]
mod tests {
    use super::testing::{anew, exposed, random};
    use super::*;
    use crate::aux_recursors::{self, AuxRecursors};
    use crate::protected_names::{self, ProtectedNames};
    use crate::source::scope::simp;
    use fln_core::expr::Expr;
    use fln_core::level::Level;
    use fln_env::constants::{
        ConstantInfo, ConstantVal, DefinitionSafety, DefinitionVal, ReducibilityHints,
    };

    fn declare(env: &Environment, name: &Name) -> Environment {
        env.add_decl(ConstantInfo::Defn(DefinitionVal {
            base: ConstantVal {
                name: name.clone(),
                level_params: Vec::new(),
                type_: Expr::sort(Level::one()),
            },
            value: Expr::sort(Level::zero()),
            hints: ReducibilityHints::Abbrev,
            safety: DefinitionSafety::Safe,
            all: vec![name.clone()],
        }))
        .unwrap()
    }

    /// Sets of names and the simp rules, after every row of a history that returns to abandoned
    /// branches, repeats tags (which is refused) and declares what an import had hidden.
    #[test]
    fn journals_that_go_on_read_as_they_do_anew() {
        let name = |at: usize| Name::from_components([format!("def{at}").as_str()]);
        for with_hidden_names in [false, true] {
            let mut random = random();
            let mut start = Environment::new();
            for at in 0..24 {
                start = declare(&start, &name(at));
            }
            if with_hidden_names {
                for at in (0..24).step_by(3) {
                    start = protected_names::register_module(&start, &[name(at)]).unwrap();
                    start = aux_recursors::register_module(&start, &[name(at + 1)]).unwrap();
                    start = simp::update(&start, &name(at), Some((1000, false))).unwrap();
                }
                let journals = [
                    protected_names::journal_name(),
                    aux_recursors::journal_name(),
                    simp::export::journal_name(),
                ];
                start = exposed(&start, &journals, |shown| {
                    (0..24).any(|at| at % 4 != 3 && *shown == name(at))
                });
            }
            let mut history = vec![(start, 24)];
            let mut refused = 0;
            for step in 0..400 {
                let from = if random(6) == 0 {
                    random(history.len())
                } else {
                    history.len() - 1
                };
                let (env, mut names) = history[from].clone();
                let picked = name(random(names));
                let next = if !env.contains(&picked) {
                    declare(&env, &picked)
                } else {
                    match random(6) {
                        0 => protected_names::register_module(&env, &[picked]).unwrap(),
                        1 => aux_recursors::register_module(&env, &[picked]).unwrap(),
                        2 => {
                            let priority = [100, 1000, 1000][random(3)];
                            simp::update(&env, &picked, Some((priority, false))).unwrap()
                        }
                        3 => {
                            let rules = simp::read(&env).unwrap();
                            let known = rules.iter().any(|rule| rule.declaration == picked);
                            let next = simp::update(&env, &picked, None).unwrap();
                            assert_eq!(!next.has_same_extensions(&env), known, "step {step}");
                            next
                        }
                        _ => {
                            names += 1;
                            declare(&env, &name(names - 1))
                        }
                    }
                };
                let protected = ProtectedNames::read(&next);
                assert_eq!(
                    protected,
                    anew(|| ProtectedNames::read(&next)),
                    "step {step}"
                );
                let recursors = AuxRecursors::read(&next);
                assert_eq!(recursors, anew(|| AuxRecursors::read(&next)), "step {step}");
                let rules = simp::read(&next);
                assert_eq!(rules, anew(|| simp::read(&next)), "step {step}");
                rules.unwrap();
                if protected.is_ok() && recursors.is_ok() {
                    history.push((next, names));
                } else {
                    refused += 1;
                }
            }
            assert!(refused > 10 && history.len() > 200);
        }
    }
}
