//! Tables decoded from environment journals, kept between the commands of a file.
//!
//! A command that asks for a table such as "every registered structure" used to decode and
//! validate the whole journal, imported modules included, although a command rarely adds a row.
use fln_core::name::Name;
use fln_env::environment::Environment;
use fln_env::extensions::ExtensionEntry;
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::sync::Arc;
use std::thread::LocalKey;

/// The declaration that `row` is about, in a journal whose rows are `magic` and one declaration.
pub(crate) fn subject(row: &ExtensionEntry, magic: &[u8]) -> Option<Name> {
    let mut rest = row.payload.strip_prefix(magic)?;
    crate::instances::read_name(&mut rest).ok()
}

/// The declaration that `row` is about, if it is about a single one: the row of a journal whose
/// rows are `magic`, the number of declarations, and each with what is recorded of it.
pub(crate) fn only_subject(row: &ExtensionEntry, magic: &[u8]) -> Option<Name> {
    subject(row, &[magic, &1_u32.to_le_bytes()[..]].concat())
}

/// How many tables are kept. A command tries its registrations on a branch before it publishes
/// them, so the table before the last one is asked for again, and the commands of a `module` file
/// ask by turns in its private world and in the exported one: that makes four, beside the tables
/// of what those two worlds import.
pub(crate) const KEPT: usize = 6;

/// Which of the tables that were read in `anchors`, the one used last at the end, makes room for
/// another: the one used longest ago, except the table of imports that another one goes on from.
/// What a file adds to its imports is read again soon, and the imports are not. So their table
/// stays, and every version of a file that is being edited goes on from there. The table of
/// imports that no file has any more makes room like any other.
pub(crate) fn to_give_up<'a>(anchors: impl Iterator<Item = &'a Environment>) -> usize {
    let anchors: Vec<_> = anchors.collect();
    let goes_on = |later: &Environment, earlier: &Environment| {
        later.is_declaration_extension_of(earlier) && !earlier.is_declaration_extension_of(later)
    };
    let makes_room = |anchor: &&Environment| {
        anchors.iter().any(|other| goes_on(anchor, other))
            || !anchors.iter().any(|other| goes_on(other, anchor))
    };
    anchors.iter().position(makes_room).unwrap_or(0)
}

/// The last tables decoded, each with the environment it was decoded in and the names its rows
/// mention that were not visible there.
///
/// A table holds in every environment that only adds declarations to that one, leaves
/// `journals` alone and still declares none of the hidden names: a row was validated against
/// admitted declarations, and an admitted declaration never changes. The anchor stays where it
/// was, so abandoned branches and re-elaborated suffixes of a file find it too. The next command
/// is a step or two from where the table was used last.
#[derive(Clone)]
pub(crate) struct JournalMemo<T> {
    /// The one used last is at the end.
    kept: Vec<Kept<T>>,
}

#[derive(Clone)]
struct Kept<T> {
    anchor: Environment,
    /// Where the table was used last.
    last: Environment,
    hidden: Arc<BTreeSet<Name>>,
    table: T,
}

impl<T> Kept<T> {
    /// An environment that has the table, if `env` only adds to it, leaves `journals` alone and
    /// declares none of the hidden names.
    fn before(&self, env: &Environment, journals: &[&Name]) -> Option<&Environment> {
        [&self.last, &self.anchor].into_iter().find(|earlier| {
            env.preserves_extensions_from(earlier, journals)
                && env.hidden_names_still_absent(earlier, &self.hidden)
        })
    }
}

/// The table of an environment whose journals went on: what the rows after `rows` are added to.
pub(crate) struct Prefix<T, const N: usize> {
    /// How many rows of each journal the table holds.
    pub(crate) rows: [usize; N],
    pub(crate) hidden: Arc<BTreeSet<Name>>,
    pub(crate) table: T,
}

impl<T> Default for JournalMemo<T> {
    fn default() -> Self {
        Self { kept: Vec::new() }
    }
}

impl<T: Clone> JournalMemo<T> {
    pub(crate) const fn new() -> Self {
        Self { kept: Vec::new() }
    }

    pub(crate) fn get(&mut self, env: &Environment, journals: &[&Name]) -> Option<T> {
        self.use_in(env, journals).map(|kept| kept.table.clone())
    }

    /// The table that holds in `env`, which is now the one used last, and there.
    fn use_in(&mut self, env: &Environment, journals: &[&Name]) -> Option<&mut Kept<T>> {
        let holds = |kept: &Kept<T>| kept.before(env, journals).is_some();
        let at = self.kept.iter().rposition(holds)?;
        self.kept[at..].rotate_left(1);
        let kept = self.kept.last_mut()?;
        kept.last = env.clone();
        Some(kept)
    }

    /// Keep `table`, which mentions no hidden name. A table that holds in `env` already gives it
    /// its place: the new one says the same, and more that was found out since.
    pub(crate) fn put(&mut self, env: &Environment, journals: &[&Name], table: T) {
        match self.use_in(env, journals) {
            Some(kept) => kept.table = table,
            None => self.set(env, Arc::default(), table),
        }
    }

    /// The table that holds the most rows of `env`'s `journals`, if its rows are the first ones
    /// there and still mean the same.
    pub(crate) fn prefix<const N: usize>(
        &self,
        env: &Environment,
        journals: [&Name; N],
    ) -> Option<Prefix<T, N>> {
        let prefixes = self.kept.iter().filter_map(|kept| {
            let earlier = kept.before(env, &[])?;
            let mut rows = [0; N];
            for (rows, journal) in rows.iter_mut().zip(journals) {
                let Some(old) = earlier.extension(journal) else {
                    continue;
                };
                let new = env.extension(journal)?;
                if old.descriptor != new.descriptor
                    || old.len() > new.len()
                    || !new.shares_structural_prefix(old)
                    || !env.validates_as(earlier, journal)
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
            let given_up = to_give_up(self.kept.iter().map(|kept| &kept.anchor));
            self.kept.remove(given_up);
        }
        self.kept.push(Kept {
            anchor: env.clone(),
            last: env.clone(),
            hidden,
            table,
        });
    }
}

/// The memos of one thread for `N` kinds of a table.
pub(crate) type Memos<T, const N: usize> = [RefCell<JournalMemo<T>>; N];

/// The table of `env` from `memo`, or else from `read`, with the names its rows mention that are
/// not visible. A failure is not kept.
pub(crate) fn read<T: Clone, E>(
    memo: &RefCell<JournalMemo<T>>,
    env: &Environment,
    journals: &[&Name],
    read: impl FnOnce() -> Result<(T, BTreeSet<Name>), E>,
) -> Result<T, E> {
    if let Some(table) = memo.borrow_mut().get(env, journals) {
        return Ok(table);
    }
    let (table, hidden) = read()?;
    memo.borrow_mut().set(env, Arc::new(hidden), table.clone());
    Ok(table)
}

/// What this thread has kept, for the threads that call the result ([`crate::warm`]).
pub(crate) fn hand_over<T: Clone + Send + Sync + 'static, const N: usize>(
    memos: &'static LocalKey<Memos<T, N>>,
) -> crate::warm::Installer {
    let kept = memos.with(|memos| memos.each_ref().map(|memo| memo.borrow().clone()));
    Box::new(move || {
        memos.with(|memos| {
            for (memo, kept) in memos.iter().zip(&kept) {
                memo.replace(kept.clone());
            }
        });
    })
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
    use crate::noncomputable;
    use crate::protected_names::{self, ProtectedNames};
    use crate::source::scope::simp::{self, defeq};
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

    fn name(at: usize) -> Name {
        Name::from_components([format!("def{at}").as_str()])
    }

    /// A file that is being edited goes on from its imports in every version. Their table stays,
    /// however long ago it was used.
    #[test]
    fn the_table_of_the_imports_makes_no_room_for_those_of_a_file() {
        let imports = declare(&Environment::new(), &name(0));
        let others = declare(&Environment::new(), &name(9));
        let version = |at| declare(&imports, &name(at));
        let (first, second, third) = (version(1), version(2), version(3));
        for (anchors, given_up) in [
            (vec![&imports, &first, &second, &third], 1),
            (vec![&second, &imports, &third, &first], 0),
            // Imports that no kept table goes on from.
            (vec![&imports, &others, &second, &third], 1),
            (vec![&others, &imports, &second, &third], 0),
            // Where none goes on from another, the one used longest ago.
            (vec![&imports, &others], 0),
            (vec![&others, &imports], 0),
            // The same environment twice does not go on from itself.
            (vec![&imports, &imports, &others], 0),
        ] {
            assert_eq!(to_give_up(anchors.into_iter()), given_up);
        }

        let mut memo = JournalMemo::new();
        let none = || Arc::new(BTreeSet::new());
        memo.set(&imports, none(), 0);
        let last = version(8);
        for at in 1..=8 {
            memo.set(&version(at), none(), at);
        }
        memo.set(&last, none(), 8);
        assert_eq!(memo.get(&last, &[]), Some(8));
        assert_eq!(memo.get(&imports, &[]), Some(0));
    }

    /// The tables of files with other imports, however many there were, take no room from the two
    /// worlds of the file at hand: each has its imports and its last two tables. A table here
    /// holds until the next declaration, so an answer is the table of that very world.
    #[test]
    fn earlier_imports_take_no_room_from_the_file_at_hand() {
        let mut memo = JournalMemo::new();
        let none = || Arc::new(BTreeSet::new());
        for at in 100..110 {
            let imports = declare(&Environment::new(), &name(at));
            memo.set(&imports, none(), at);
            memo.set(&declare(&imports, &name(1)), none(), at);
        }
        let mut worlds = [201, 202].map(|at| declare(&Environment::new(), &name(at)));
        let until = |next| Arc::new(BTreeSet::from([name(next)]));
        for (world, table) in worlds.iter().zip([0, 1000]) {
            memo.set(world, until(1), table);
        }
        let imports = worlds.clone();
        for at in 1..=8 {
            for (world, table) in worlds.iter_mut().zip([0, 1000]) {
                let before = world.clone();
                *world = declare(world, &name(at));
                memo.set(world, until(at + 1), table + at);
                assert_eq!(memo.get(&before, &[]), Some(table + at - 1));
                assert_eq!(memo.get(world, &[]), Some(table + at));
            }
        }
        for (imports, table) in imports.iter().zip([0, 1000]) {
            assert_eq!(memo.get(imports, &[]), Some(table));
        }
    }

    /// A row about one declaration names it, whatever else it says; one about several, such as an
    /// imported module's, names none, and neither does the row of another journal.
    #[test]
    fn a_row_about_one_declaration_names_it() {
        use crate::deprecations::{self, Deprecation};
        use crate::eliminator_tags::{self, TagKind};
        use crate::macro_inline::{self, Kind};
        type Subject = fn(&Name, &ExtensionEntry) -> Option<Name>;

        let start = declare(&declare(&Environment::new(), &name(0)), &name(1));
        let both = [name(0), name(1)];
        let deprecated = |declarations: &[Name]| {
            let entries: Vec<_> = declarations
                .iter()
                .map(|declaration| Deprecation {
                    declaration: declaration.clone(),
                    new_name: Some(name(7)),
                    text: None,
                    since: Some("today".to_owned()),
                })
                .collect();
            deprecations::register_module(&start, &entries).unwrap()
        };
        let protected = |names: &[Name]| protected_names::register_module(&start, names).unwrap();
        let sparse = |names: &[Name]| {
            eliminator_tags::register_module(&start, TagKind::SparseCasesOn, names).unwrap()
        };
        let inline = |kind| macro_inline::register_kind(&start, &name(1), kind).unwrap();
        let cases: [(Environment, Name, Subject, bool); 9] = [
            (
                protected(&both[1..]),
                protected_names::journal_name(),
                protected_names::row_subject,
                true,
            ),
            (
                protected(&both),
                protected_names::journal_name(),
                protected_names::row_subject,
                false,
            ),
            (
                deprecated(&both[1..]),
                deprecations::journal_name(),
                deprecations::row_subject,
                true,
            ),
            (
                deprecated(&both),
                deprecations::journal_name(),
                deprecations::row_subject,
                false,
            ),
            (
                noncomputable::register(&start, &name(1)).unwrap(),
                noncomputable::journal_name(),
                noncomputable::row_subject,
                true,
            ),
            (
                inline(Kind::Inline),
                Kind::Inline.journal_name(),
                macro_inline::row_subject,
                true,
            ),
            (
                inline(Kind::MacroInline),
                Kind::MacroInline.journal_name(),
                macro_inline::row_subject,
                true,
            ),
            (
                sparse(&both[1..]),
                eliminator_tags::journal_name(TagKind::SparseCasesOn),
                eliminator_tags::row_subject,
                false,
            ),
            (
                sparse(&both[1..]),
                eliminator_tags::journal_name(TagKind::SparseCasesOn),
                protected_names::row_subject,
                false,
            ),
        ];
        for (at, (env, journal, subject, names_it)) in cases.iter().enumerate() {
            let rows = env.extension(journal).unwrap().entries();
            let row = rows.last().unwrap();
            let expected = names_it.then(|| name(1));
            assert_eq!(subject(journal, row), expected, "case {at}");
            assert_eq!(subject(&name(0), row), None, "case {at}, another journal");
        }
    }

    /// The two sets of tags for `dsimp`, or an error, and what reading them was charged.
    fn defeq_tags(env: &Environment) -> (Result<[Vec<Name>; 2], String>, usize) {
        let mut ticks = 0;
        let tags = defeq::read_tags(env, || {
            ticks += 1;
            Ok(())
        });
        let listed = |tags: crate::ordered::OrdSet<Name>| tags.iter().cloned().collect();
        let tags = tags.map(|(strict, backward)| [listed(strict), listed(backward)]);
        (tags.map_err(|error| format!("{error:?}")), ticks)
    }

    /// Sets of names and the simp rules, after every row of a history that returns to abandoned
    /// branches, repeats tags (which is refused) and declares what an import had hidden.
    #[test]
    fn journals_that_go_on_read_as_they_do_anew() {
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
                    start = noncomputable::register(&start, &name(at)).unwrap();
                    start = defeq::register_imported(&start, &name(at)).unwrap();
                    start = defeq::register_backward(&start, &name(at + 1)).unwrap();
                }
                let journals = [
                    noncomputable::journal_name(),
                    defeq::journal_name(),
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
            for step in 0..600 {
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
                    match random(12) {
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
                        4 => noncomputable::register(&env, &picked).unwrap(),
                        5 => defeq::register_imported(&env, &picked).unwrap(),
                        6 => defeq::register_backward(&env, &picked).unwrap(),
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
                let tagged = noncomputable::read(&next);
                assert_eq!(tagged, anew(|| noncomputable::read(&next)), "step {step}");
                let tags = defeq_tags(&next);
                assert_eq!(tags, anew(|| defeq_tags(&next)), "step {step}");
                assert_eq!(tags, defeq_tags(&next), "step {step}");
                if protected.is_ok() && recursors.is_ok() && tagged.is_ok() && tags.0.is_ok() {
                    history.push((next, names));
                } else {
                    refused += 1;
                }
            }
            assert!(refused > 10 && history.len() > 200);
        }
    }

    /// A definition whose body is hidden binds the journal of its hint alone. That spoils the
    /// table of these hints, and no other.
    #[test]
    fn a_journal_that_is_bound_alone_spoils_its_own_table_only() {
        use crate::macro_inline::{self, Kind};

        let start = declare(&declare(&Environment::new(), &name(0)), &name(1));
        let start = macro_inline::register_kind(&start, &name(0), Kind::Inline).unwrap();
        let start = protected_names::register_module(&start, &[name(0)]).unwrap();
        let journals = [Kind::Inline.journal_name(), protected_names::journal_name()];
        let shown = exposed(&start, &journals, |_| true);
        let public = shown
            .add_decl(ConstantInfo::Axiom(fln_env::constants::AxiomVal {
                base: ConstantVal {
                    name: name(2),
                    level_params: Vec::new(),
                    type_: Expr::sort(Level::one()),
                },
                is_unsafe: false,
            }))
            .unwrap();
        let complete = declare(&start, &name(2));
        let mut memo = JournalMemo::new();
        memo.set(&public, Arc::default(), ());
        let tagged =
            macro_inline::register_projected(&public, &complete, &name(2), Kind::Inline).unwrap();
        let [inline, protected] = &journals;
        // A memo belongs to one table: it goes on from where that table was found last.
        assert_eq!(memo.clone().get(&tagged, &[protected]), Some(()));
        assert_eq!(memo.clone().get(&tagged, &[inline]), None);
        let rows = |journal| memo.prefix(&tagged, [journal]).map(|prefix| prefix.rows);
        assert_eq!(rows(protected), Some([1]));
        assert!(rows(inline).is_none());
        let read = macro_inline::read_kind(&tagged, Kind::Inline).unwrap();
        assert_eq!(read, BTreeSet::from([name(0), name(2)]));
        // Without its world the row says something of a constant that is no definition.
        let row = &tagged
            .extension(inline)
            .unwrap()
            .entries()
            .last()
            .unwrap()
            .payload;
        let unbound = public
            .push_extension_entry(inline, Arc::clone(row))
            .unwrap();
        assert!(anew(|| macro_inline::read_kind(&unbound, Kind::Inline)).is_err());
    }

    /// The commands of a `module` file ask by turns in worlds that do not come from each other.
    #[test]
    fn the_tables_of_several_worlds_go_on_beside_each_other() {
        let journal = protected_names::journal_name();
        let mut worlds: Vec<_> = (0..KEPT)
            .map(|at| declare(&Environment::new(), &name(at)))
            .collect();
        let mut memo = JournalMemo::new();
        for (at, world) in worlds.iter().enumerate() {
            memo.set(world, Arc::default(), at);
        }
        let first = worlds[0].clone();
        for round in 0..5 {
            for (at, world) in worlds.iter_mut().enumerate() {
                *world = declare(world, &name(KEPT + round));
                assert_eq!(memo.get(world, &[&journal]), Some(at));
            }
        }
        // A branch that leaves before the place of the last use finds the table as well.
        let aside = declare(&first, &name(100));
        assert_eq!(memo.get(&aside, &[&journal]), Some(0));
        // The table that nobody has used for longest makes room.
        let other = declare(&Environment::new(), &name(200));
        assert_eq!(memo.get(&other, &[&journal]), None);
        memo.set(&other, Arc::default(), KEPT);
        assert_eq!(memo.get(&worlds[1], &[&journal]), None);
        for (at, world) in worlds.iter().enumerate().skip(2) {
            assert_eq!(memo.get(world, &[&journal]), Some(at));
        }
        assert_eq!(memo.get(&other, &[&journal]), Some(KEPT));
    }
}
