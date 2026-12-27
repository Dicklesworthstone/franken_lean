//! The tables nearly every command asks for, read from an imported environment on other threads.
//!
//! Each table is decoded and validated once and then kept by the thread that read it. Reading them
//! all takes about as long as opening the library itself, and nothing else has to happen first. So
//! [`Tables::read`] reads them side by side, while the thread that will elaborate a file is still
//! busy with the file's imports, and [`Tables::install`] hands them over to that thread.
//!
//! This changes when a table is read and nothing else. A table that cannot be read is not kept, so
//! the elaborating thread reads it itself, at the point where it needs it, and reports the error.
use crate::source::{CommonTables, ReplayAhead};
use crate::{
    aliases, aux_recursors, csimp, deprecations, eliminator_tags, externs, grind_patterns,
    implemented_by, instances, macro_inline, noncomputable, protected_names, records, reducibility,
    symm,
};
use fln_env::environment::Environment;
use std::cell::Cell;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread::{JoinHandle, Scope, ScopedJoinHandle};

/// Keeps, for the thread that calls it, a table that another thread has read.
pub(crate) type Installer = Box<dyn Fn() + Send + Sync>;

/// Rows are decoded without deep recursion, but a declaration's type may be a tall term.
const STACK_BYTES: usize = 64 * 1024 * 1024;

/// Without another thread there is nothing to hand over, and the tables are read when needed.
fn reader<'scope>(
    scope: &'scope Scope<'scope, '_>,
    read: impl FnOnce() -> Vec<Installer> + Send + 'scope,
) -> Option<ScopedJoinHandle<'scope, Vec<Installer>>> {
    std::thread::Builder::new()
        .name("fln-tables".to_owned())
        .stack_size(STACK_BYTES)
        .spawn_scoped(scope, read)
        .ok()
}

/// An environment that commands are elaborated in. Their code is compiled in the same one, or in
/// one that has the bodies this one hides.
#[derive(Clone, Copy)]
pub struct View<'a> {
    pub environment: &'a Environment,
    pub compiled_in: &'a Environment,
}

impl<'a> View<'a> {
    fn whole(environment: &'a Environment) -> Self {
        Self {
            environment,
            compiled_in: environment,
        }
    }
}

#[derive(Clone)]
#[must_use]
pub struct Tables(Vec<Arc<dyn Fn() + Send + Sync>>);

impl Tables {
    pub fn read(env: &Environment) -> Self {
        Self::read_views(&[View::whole(env)], None)
    }

    /// The tables of `views`, the first of which is asked most.
    fn read_views(views: &[View<'_>], ahead: Option<&Ahead>) -> Self {
        let first = views.first().copied();
        // The tables of the last one read are found first.
        let views = move || views.iter().rev().map(|view| view.environment);
        // Instances and reducibility read the same fold of the instance journals.
        let (instances_read, instances_for_reducibility) = std::sync::mpsc::channel();
        let instances = move || {
            for view in views() {
                let sent = Cell::new(false);
                let registry = instances::read_for_hand_over(view, |replay| {
                    // The reader is gone only if it failed, and then nobody needs the fold.
                    let _ = instances_read.send(Some(replay));
                    sent.set(true);
                });
                if !sent.get() {
                    let _ = instances_read.send(None);
                }
                if let Some((ahead, registry)) = ahead.zip(registry) {
                    ahead.spawn(view, move |env| {
                        let _ = registry.search_index(env);
                    });
                }
            }
            vec![instances::hand_over()]
        };
        let reducibility = move || {
            for view in views() {
                let asked = Cell::new(false);
                let fold = || {
                    asked.set(true);
                    instances_for_reducibility.recv().ok().flatten()
                };
                let read = reducibility::read_beside(view, fold).is_ok();
                if !asked.get() {
                    // The next view must not get the fold of this one.
                    let _ = instances_for_reducibility.recv();
                }
                if read {
                    use eliminator_tags::TagKind::{ElabAsElim, SparseCasesOn};
                    for kind in [ElabAsElim, SparseCasesOn] {
                        let _ = eliminator_tags::read_arc(view, kind);
                    }
                }
            }
            vec![reducibility::hand_over(), eliminator_tags::hand_over()]
        };
        let compiler = move || {
            if let Some(View { compiled_in, .. }) = first {
                let _ = csimp::read_arc(compiled_in);
                let _ = csimp::read_imported_arc(compiled_in);
                let _ = implemented_by::ImplementedByTable::read(compiled_in);
                let _ = externs::ExternTable::read(compiled_in);
                let _ = macro_inline::read_kind_arc(compiled_in, macro_inline::Kind::MacroInline);
            }
            vec![
                csimp::hand_over(),
                implemented_by::hand_over(),
                externs::hand_over(),
                macro_inline::hand_over(),
            ]
        };
        let names = move || {
            for view in views() {
                let _ = protected_names::ProtectedNames::read(view);
                let _ = aux_recursors::AuxRecursors::read(view);
                let _ = aux_recursors::AuxRecursors::read_no_confusion(view);
                let _ = aliases::AliasTable::read(view);
                let _ = deprecations::Deprecations::read_arc(view);
                let _ = noncomputable::read_arc(view);
            }
            vec![
                protected_names::hand_over(),
                aux_recursors::hand_over(),
                aliases::hand_over(),
                deprecations::hand_over(),
                noncomputable::hand_over(),
            ]
        };
        let structures = move || {
            for view in views() {
                let _ = records::imported::ImportedStructures::read(view);
                let _ = records::inheritance::RecordParents::read(view);
            }
            vec![records::imported::hand_over()]
        };
        let relations = move || {
            for view in views() {
                let _ = symm::read(view);
            }
            vec![symm::hand_over()]
        };
        std::thread::scope(|scope| {
            let readers = [
                reader(scope, instances),
                reader(scope, reducibility),
                reader(scope, compiler),
                reader(scope, names),
                reader(scope, structures),
                reader(scope, relations),
            ];
            Self(
                readers
                    .into_iter()
                    .flatten()
                    .filter_map(|reader| reader.join().ok())
                    .flatten()
                    .map(Arc::from)
                    .collect(),
            )
        })
    }

    /// [`Self::read`] for the environments that the commands of a file ask in: `views`, the one
    /// they are elaborated in first, or `env` if there are none. With `ahead`, begin to read those
    /// tables too that take longer than the others, and do not wait for them.
    pub fn read_with(env: &Environment, views: &[View<'_>], ahead: Option<&Ahead>) -> Self {
        let alone = [View::whole(env)];
        let views = if views.is_empty() { &alone } else { views };
        let env = views[0].environment;
        let Some((ahead, replay)) = ahead.and_then(|ahead| Some((ahead, ahead.rules.as_ref()?)))
        else {
            return Self::read_views(views, ahead);
        };
        let Some(simp) = &ahead.simp else {
            let rules = replay.clone();
            ahead.spawn(env, move |env| rules.read(env));
            let mut read = Self::read_views(views, Some(ahead));
            read.0.push(Arc::from(replay.hand_over()));
            return read;
        };
        let spawn = |read: fn(&CommonTables, &Environment), known: Option<Self>| {
            let tables = simp.clone();
            ahead.spawn(env, move |env| {
                if let Some(known) = known {
                    known.install();
                }
                read(&tables, env);
            })
        };
        let (tables, rules) = (simp.clone(), replay.clone());
        ahead.spawn(env, move |env| tables.read_default_set(&rules, env));
        spawn(CommonTables::read_original_kinds, None);
        let mut read = Self::read_views(views, Some(ahead));
        read.0.push(Arc::from(simp.hand_over()));
        spawn(CommonTables::build_rule_index, Some(read.clone()));
        spawn(CommonTables::build_candidates, Some(read.clone()));
        // Only for the thread that runs the commands: it is the one that registers rules.
        read.0.push(Arc::from(replay.hand_over()));
        read
    }

    /// What the calling thread has kept, for threads that will elaborate commands of the same file.
    /// They also share with it, from then on, the tables `simp` reads.
    pub fn of_this_thread() -> Self {
        let kept = [
            instances::hand_over(),
            reducibility::hand_over(),
            eliminator_tags::hand_over(),
            csimp::hand_over(),
            implemented_by::hand_over(),
            externs::hand_over(),
            macro_inline::hand_over(),
            protected_names::hand_over(),
            aux_recursors::hand_over(),
            records::imported::hand_over(),
            aliases::hand_over(),
            deprecations::hand_over(),
            noncomputable::hand_over(),
            grind_patterns::hand_over(),
            symm::hand_over(),
            crate::source::scope::simp::defeq::hand_over(),
            crate::source::scope::simp::hand_over(),
            crate::source::simp_tables(),
        ];
        Self(kept.into_iter().map(Arc::from).collect())
    }

    /// Keep the tables for the calling thread, in place of what it has kept so far.
    pub fn install(&self) {
        for install in &self.0 {
            install();
        }
    }
}

/// Tables that threads of their own read while a file is already being elaborated: the index of
/// the instances, the imported `simp` rules for a file that registers some of its own, and for a
/// file that uses `simp` those of its default set.
///
/// A command that needs one of them while it is being read waits for that one, and reads what
/// nobody has begun to read. It is charged the same either way. Once this is dropped, what has not
/// been begun is left out. Nobody waits for the rest: a reader has nothing to finish that anyone
/// else could miss.
pub struct Ahead {
    simp: Option<CommonTables>,
    rules: Option<ReplayAhead>,
    dropped: Arc<AtomicBool>,
}

impl Ahead {
    /// `registers_rules` says that a file has `@[simp]` theorems or declares inductive types,
    /// whose `sizeOf` equations are such rules.
    #[must_use]
    pub fn new(uses_simp: bool, registers_rules: bool) -> Self {
        Self {
            simp: uses_simp.then(CommonTables::default),
            rules: (uses_simp || registers_rules).then(ReplayAhead::default),
            dropped: Arc::default(),
        }
    }

    /// Without another thread nothing is read ahead.
    fn spawn(
        &self,
        env: &Environment,
        read: impl FnOnce(&Environment) + Send + 'static,
    ) -> Option<JoinHandle<()>> {
        let (dropped, env) = (Arc::clone(&self.dropped), env.clone());
        std::thread::Builder::new()
            .name("fln-ahead".to_owned())
            .stack_size(STACK_BYTES)
            .spawn(move || {
                if !dropped.load(Ordering::Relaxed) {
                    read(&env);
                }
            })
            .ok()
    }
}

impl Drop for Ahead {
    fn drop(&mut self) {
        self.dropped.store(true, Ordering::Relaxed);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    type Read = (
        Arc<csimp::Rules>,
        Arc<protected_names::ProtectedNames>,
        Arc<reducibility::ReducibilityTable>,
    );

    fn read(env: &Environment) -> Read {
        (
            csimp::read_arc(env).unwrap(),
            protected_names::ProtectedNames::read(env).unwrap(),
            reducibility::table(env).unwrap(),
        )
    }

    fn are_the_same(left: &Read, right: &Read) -> [bool; 3] {
        [
            Arc::ptr_eq(&left.0, &right.0),
            Arc::ptr_eq(&left.1, &right.1),
            Arc::ptr_eq(&left.2, &right.2),
        ]
    }

    fn on_a_new_thread<R: Send>(work: impl FnOnce() -> R + Send) -> R {
        std::thread::scope(|scope| scope.spawn(work).join().unwrap())
    }

    #[test]
    fn a_table_handed_over_is_the_one_that_was_read() {
        let env = Environment::new();
        let here = read(&env);
        let tables = Tables::of_this_thread();
        for _ in 0..2 {
            let there = on_a_new_thread(|| {
                tables.install();
                read(&env)
            });
            assert_eq!(are_the_same(&here, &there), [true; 3]);
        }
        let alone = on_a_new_thread(|| read(&env));
        assert_eq!(are_the_same(&here, &alone), [false; 3]);
        // Handing a table over does not take it away.
        assert_eq!(are_the_same(&here, &read(&env)), [true; 3]);
    }

    #[test]
    fn tables_read_side_by_side_are_kept_by_the_thread_that_installs_them() {
        let env = Environment::new();
        let tables = Tables::read(&env);
        assert_eq!(tables.0.len(), 14);
        let [first, second] = [(); 2].map(|()| {
            on_a_new_thread(|| {
                tables.install();
                read(&env)
            })
        });
        assert_eq!(are_the_same(&first, &second), [true; 3]);
    }

    #[test]
    fn the_tables_of_all_views_are_kept_together() {
        let axiom_named = |label: &str| {
            fln_env::constants::ConstantInfo::Axiom(fln_env::constants::AxiomVal {
                base: fln_env::constants::ConstantVal {
                    name: fln_core::name::Name::from_components([label]),
                    level_params: Vec::new(),
                    type_: fln_core::expr::Expr::sort(fln_core::level::Level::one()),
                },
                is_unsafe: false,
            })
        };
        let (env, axiom) = (Environment::new(), axiom_named("a"));
        let name = axiom.name().clone();
        let other = env.add_decl(axiom).unwrap();
        let other =
            reducibility::register(&other, &name, reducibility::Reducibility::Reducible).unwrap();
        let views = [View::whole(&env), View::whole(&other)];
        // The environment that has no views of its own is not looked at.
        let alone = env.add_decl(axiom_named("b")).unwrap();
        let both = Tables::read_with(&alone, &views, None);
        let read = || {
            both.install();
            [&env, &other].map(|view| reducibility::table(view).unwrap())
        };
        let (first, second) = (on_a_new_thread(read), on_a_new_thread(read));
        for (first, second) in first.iter().zip(&second) {
            assert!(Arc::ptr_eq(first, second));
        }
        assert_eq!(first.each_ref().map(|table| table.len()), [0, 1]);
    }

    #[test]
    fn what_simp_reads_is_read_beside_the_others_and_handed_over_with_them() {
        let env = Environment::new();
        let ahead = Ahead::new(true, false);
        let tables = Tables::read_with(&env, &[], Some(&ahead));
        assert_eq!(tables.0.len(), 16);
        let [first, second] = [(); 2].map(|()| {
            on_a_new_thread(|| {
                tables.install();
                read(&env)
            })
        });
        assert_eq!(are_the_same(&first, &second), [true; 3]);
        let tables = |registers| Tables::read_with(&env, &[], Some(&Ahead::new(false, registers)));
        assert_eq!(tables(false).0.len(), 14);
        assert_eq!(tables(true).0.len(), 15);
    }

    #[test]
    fn a_reader_that_has_not_begun_when_its_owner_goes_reads_nothing() {
        let ahead = Ahead::new(false, false);
        let begin = |read: fn(&Environment)| ahead.spawn(&Environment::new(), read).unwrap();
        assert!(begin(|_| panic!("it has begun")).join().is_err());
        ahead.dropped.store(true, Ordering::Relaxed);
        assert!(begin(|_| panic!("nobody needs it")).join().is_ok());
    }
}
