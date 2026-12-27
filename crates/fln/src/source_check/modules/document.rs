//! A file that is run again each time its text changes, as in an editor.
//!
//! What each of its commands found when its turn came is kept. The commands up to the first one
//! that differs from what it was would find the same again, so the next run begins there, and what
//! was observed of the commands before it still holds. A run is the ordinary one of
//! [`super::execution`] in every other respect.
use super::execution::{ModuleRun, SourceProgramLimits};
use super::visibility::{PublicWorld, PublicWorldSnapshot};
use super::*;
use crate::source_check::scopes::Scopes;
use crate::{EvaluationPresentation, SourceCommandObservation};
use fln_elab::warm::{Ahead, Tables, View};
use fln_parse::extensions::FileHistory;
use std::collections::BTreeSet;
use std::ops::Range;
use std::sync::Arc;

/// Where a run of a file begins, and what it keeps for the next one.
#[derive(Default)]
pub(crate) struct Course<'a> {
    /// The place in the file of the first command to run.
    pub(crate) first: usize,
    /// What that command finds, if it is not what the first command of the file does.
    pub(crate) start: Option<Start>,
    pub(crate) marks: Option<&'a mut Marks>,
    /// Asked before each command, and by the programs that commands run.
    pub(crate) cancellation: Option<&'a dyn CancellationProbe>,
}

impl Course<'_> {
    pub(super) fn start(&self) -> Option<&Start> {
        self.start.as_ref()
    }
}

/// What a command finds.
#[derive(Clone)]
pub(crate) struct Start {
    pub(crate) engine: Engine,
    pub(crate) scopes: Scopes,
    pub(crate) file_base: Environment,
    pub(crate) grammar: grammar::SourceGrammar,
    /// Its number, which counts the parts of a text that turned out to be two commands.
    pub(crate) command_index: usize,
    pub(crate) trace_bytes: usize,
    pub(crate) output_bytes: usize,
}

impl Start {
    pub(super) fn with_own_runtime_views(self) -> Self {
        Self {
            engine: self.engine.with_own_runtime_views(),
            ..self
        }
    }
}

/// The same, as the command loop has it.
pub(crate) struct State<'a> {
    pub(crate) engine: &'a Engine,
    pub(crate) scopes: &'a Scopes,
    pub(crate) file_base: &'a Environment,
    pub(crate) public: Option<&'a PublicWorld<'a>>,
    pub(crate) command_index: usize,
    pub(crate) trace_bytes: usize,
    pub(crate) output_bytes: usize,
}

#[derive(Clone)]
struct Mark {
    /// The command to begin with to find what this one does: itself, or the one before it whose
    /// text went on over this one's.
    first: usize,
    engine: Engine,
    scopes: Scopes,
    file_base: Environment,
    public: Option<PublicWorldSnapshot>,
    /// The place of its grammar in [`Marks::grammars`].
    grammar: usize,
    last_macro_scope: u64,
    command_index: usize,
    trace_bytes: usize,
    output_bytes: usize,
}

/// What each command of a file found, and what the end of the file did.
#[derive(Default)]
pub(crate) struct Marks {
    marks: Vec<Mark>,
    /// One for each edition that a mark has. Most commands leave the grammar as it is.
    grammars: Vec<grammar::SourceGrammar>,
    /// The grammar of the last run where that ended, with the tables that were built for it.
    working: Option<grammar::SourceGrammar>,
    /// The numbers of the commands that had an error.
    erred: BTreeSet<usize>,
}

impl Marks {
    /// The command at `index` in the file is next.
    pub(crate) fn keep(
        &mut self,
        index: usize,
        state: State<'_>,
        grammar: &grammar::SourceGrammar,
    ) {
        if index < self.marks.len() {
            // The first command of a run finds what it was given.
            return;
        }
        // Those that the last command had the text of were not run by themselves.
        if let Some(last) = self.marks.last().cloned() {
            self.marks.resize(index, last);
        }
        debug_assert_eq!(index, self.marks.len());
        if self
            .grammars
            .last()
            .is_none_or(|kept| kept.edition() != grammar.edition())
        {
            self.grammars.push(grammar.clone());
        }
        self.marks.push(Mark {
            first: index,
            engine: state.engine.clone(),
            scopes: state.scopes.clone(),
            file_base: state.file_base.clone(),
            public: state.public.map(PublicWorld::snapshot),
            grammar: self.grammars.len() - 1,
            last_macro_scope: grammar.last_macro_scope(),
            command_index: state.command_index,
            trace_bytes: state.trace_bytes,
            output_bytes: state.output_bytes,
        });
    }

    pub(crate) fn keep_grammar(&mut self, grammar: grammar::SourceGrammar) {
        self.working = Some(grammar);
    }

    pub(crate) fn note_error(&mut self, command_index: usize) {
        self.erred.insert(command_index);
    }

    /// How many commands of the file have been run.
    fn run(&self) -> usize {
        self.marks.len().saturating_sub(1)
    }

    /// The number of the command at `index` in the file. None before it has a higher one.
    fn command_index(&self, index: usize) -> usize {
        self.marks.get(index).map_or(0, |mark| mark.command_index)
    }

    /// The command to begin with to run the one at `index`.
    fn first_of(&self, index: usize) -> usize {
        self.marks.get(index).map_or(index, |mark| mark.first)
    }

    /// The first command to run again if those from `changed` on are not what they were.
    fn first_to_run(&self, changed: usize) -> usize {
        let first = self.first_of(changed.min(self.run()));
        // What is wrong with a command can be the first token of the next one.
        let is_wrong = first > 0
            && self
                .erred
                .range(self.command_index(first - 1)..self.command_index(first))
                .next()
                .is_some();
        if is_wrong {
            self.first_of(first - 1)
        } else {
            first
        }
    }

    /// Forget what the commands after the one at `first` found.
    fn cut(&mut self, first: usize) {
        self.marks.truncate(first + 1);
        self.erred.split_off(&self.command_index(first));
        let grammars = self.marks.last().map_or(0, |mark| mark.grammar + 1);
        self.grammars.truncate(grammars);
    }

    /// A run that stopped was observed up to the command with the number `end`. It can have gone
    /// further, and what the commands from there on showed is not known.
    fn forget_unobserved(&mut self, end: usize) {
        let kept = self.marks.partition_point(|mark| mark.command_index <= end);
        if kept < self.marks.len() {
            self.cut(kept.saturating_sub(1));
        }
    }

    /// What the command at `first` finds, if it is known.
    fn go_back(&mut self, first: usize) -> Option<(Start, Option<PublicWorldSnapshot>)> {
        self.cut(first);
        let working = self.working.take();
        let mark = self.marks.get(first)?;
        let kept = &self.grammars[mark.grammar];
        let mut grammar = working
            .filter(|working| working.edition() == kept.edition())
            .unwrap_or_else(|| kept.clone());
        grammar.return_to_macro_scope(mark.last_macro_scope);
        let start = Start {
            engine: mark.engine.clone(),
            scopes: mark.scopes.clone(),
            file_base: mark.file_base.clone(),
            grammar,
            command_index: mark.command_index,
            trace_bytes: mark.trace_bytes,
            output_bytes: mark.output_bytes,
        };
        Some((start, mark.public.clone()))
    }
}

/// A module that the file imports as source.
struct Imported {
    source: Arc<[u8]>,
    /// Those that it imports itself, and what each was.
    imports: Vec<(Name, Arc<()>)>,
    export: Arc<replay::Export>,
    commands: usize,
    theorems: usize,
    /// One of a kind for each module that has been run.
    stamp: Arc<()>,
}

/// The file after its imports.
struct World {
    module: Name,
    header: Box<[u8]>,
    imports: Vec<Arc<()>>,
    start: contexts::ModuleStart,
    /// Reads some of the tables of the imports while the first commands run.
    _ahead: Ahead,
}

impl World {
    /// Read, for the thread that calls it, what the commands of the file ask for, where the
    /// imports end. Every version of the file goes on from there. What is first read further
    /// down does not hold in a version that differs further up.
    fn read_tables(start: &contexts::ModuleStart) -> Ahead {
        fn view(engine: &Engine) -> View<'_> {
            View {
                environment: engine.environment(),
                compiled_in: engine.compiled_in(),
            }
        }
        let ahead = Ahead::new(true, true);
        let views: Vec<_> = std::iter::once(&start.engine)
            .chain(&start.public)
            .map(view)
            .collect();
        Tables::read_with(start.engine.environment(), &views, Some(&ahead)).install();
        ahead
    }
}

/// What is kept of a file between two runs. It belongs to the session that has run it, and starts
/// anew if it is given to another.
#[derive(Default)]
pub struct Document {
    contexts: Option<Arc<contexts::ImportContexts>>,
    imported: BTreeMap<Name, Imported>,
    world: Option<World>,
    marks: Marks,
    /// The text that `marks` belong to, and where its commands are.
    source: Box<[u8]>,
    commands: Vec<Range<usize>>,
    history: FileHistory,
    tables: Option<Tables>,
}

/// What a run of a [`Document`] did.
#[derive(Debug)]
pub struct DocumentRun {
    /// The run began with this command. What was observed of those before it still holds.
    pub first_command: usize,
    /// The file and the modules it imports as source, and what has been run of them, now or
    /// earlier.
    pub files: usize,
    pub commands: usize,
    pub theorems: usize,
    /// How many of the files were as before, and how many had something to run.
    pub reused_modules: usize,
    pub elaborated_modules: usize,
    /// What the source modules declare, if this run had to give it to the file.
    pub replayed_declarations: usize,
    /// Where the first command begins that has not been run.
    pub stopped_at: Option<usize>,
    /// A run that stopped early has observed the commands before that.
    pub result: Result<Outcome<()>, SourceModuleCheckError>,
}

impl Document {
    /// Whether nothing of a file is kept here yet.
    pub fn is_new(&self) -> bool {
        self.world.is_none()
    }

    /// How many commands at the start of `body` are what and where they were.
    fn unchanged(&self, body: &[(fln_parse::BytePos, &[u8])]) -> usize {
        self.commands
            .iter()
            .zip(body)
            .take_while(|(range, (at, command))| {
                range.start == at.0 && self.source.get((*range).clone()) == Some(*command)
            })
            .count()
    }

    fn forget_commands(&mut self) {
        self.marks = Marks::default();
        self.commands.clear();
    }

    /// Where the command with the number `command_index` begins. A text that turned out to be two
    /// commands has one place.
    pub fn command_at(&self, command_index: usize) -> Option<usize> {
        let index = self
            .marks
            .marks
            .partition_point(|mark| mark.command_index <= command_index)
            .checked_sub(1)?;
        self.commands.get(index).map(|range| range.start)
    }

    /// The theorems that the commands of the file have declared.
    fn theorems(&self) -> usize {
        let (Some(world), Some(mark)) = (&self.world, self.marks.marks.last()) else {
            return 0;
        };
        mark.engine
            .environment()
            .constants_added_since(world.start.engine.environment())
            .filter(|(_, info)| matches!(info, ConstantInfo::Thm(_)))
            .count()
    }
}

impl SourceModuleSession {
    /// Run `entry` of `modules` as `lean` would, beginning with the first command that is not what
    /// it was when `document` was last run. `observe` sees the commands from there on.
    pub fn execute_document(
        &self,
        document: &mut Document,
        modules: &[SourceModuleInput<'_>],
        entry: &Name,
        limits: SourceProgramLimits,
        cancellation: Option<&dyn CancellationProbe>,
        observe: &mut dyn FnMut(SourceCommandObservation<'_>),
    ) -> DocumentRun {
        let mut run = DocumentRun {
            first_command: 0,
            commands: 0,
            theorems: 0,
            files: modules.len(),
            reused_modules: 0,
            elaborated_modules: 0,
            replayed_declarations: 0,
            stopped_at: None,
            result: Ok(Outcome::Complete(())),
        };
        if !document.history.has_room() {
            document.history = FileHistory::default();
        }
        let history = document.history.clone();
        let mut observed = None;
        let mut observe = |commands: SourceCommandObservation<'_>| {
            observed = Some(commands.command_count);
            observe(commands);
        };
        run.result = history.enter(|| {
            if let Some(tables) = &document.tables {
                tables.install();
            }
            let result = self.run_document(
                document,
                modules,
                entry,
                limits,
                cancellation,
                &mut observe,
                &mut run,
            );
            document.tables = Some(Tables::of_this_thread());
            result
        });
        document
            .marks
            .forget_unobserved(observed.unwrap_or(run.first_command));
        run.commands += document.marks.command_index(document.marks.run());
        run.stopped_at = document
            .commands
            .get(document.marks.run())
            .map(|command| command.start);
        run.theorems += document.theorems();
        run
    }

    #[allow(clippy::too_many_arguments)]
    fn run_document(
        &self,
        document: &mut Document,
        modules: &[SourceModuleInput<'_>],
        entry: &Name,
        limits: SourceProgramLimits,
        cancellation: Option<&dyn CancellationProbe>,
        observe: &mut dyn FnMut(SourceCommandObservation<'_>),
        run: &mut DocumentRun,
    ) -> Result<Outcome<()>, SourceModuleCheckError> {
        let Some(contexts) = self.contexts() else {
            return Err(SourceModuleCheckError::ImportContext {
                module: entry.clone(),
                reason: "a document needs the checked imports of its session",
            });
        };
        if !document
            .contexts
            .as_ref()
            .is_some_and(|known| Arc::ptr_eq(known, contexts))
        {
            *document = Document {
                contexts: Some(Arc::clone(contexts)),
                history: document.history.clone(),
                ..Document::default()
            };
        }
        let mut meter = Meter {
            work: 0,
            bytes: 0,
            limits: limits.modules,
        };
        let plan = graph::Plan::with_implicit_init(
            modules,
            entry,
            contexts.complete.imported_modules(),
            &mut meter,
            self.uses_implicit_init(),
        )?;
        contexts::check_module_imports(Some(contexts), &plan, modules)?;
        let mut replay = contexts::ImportReplay::new(
            &contexts.complete,
            Some(contexts),
            &plan,
            modules,
            self.options(),
            cancellation,
        );
        let imports = match self.run_imported(
            document,
            &mut replay,
            limits,
            &mut meter,
            cancellation,
            run,
        )? {
            Outcome::Complete(imports) => imports,
            Outcome::Inconclusive(reason) => return Ok(Outcome::Inconclusive(reason)),
            Outcome::InternalFault(fault) => return Ok(Outcome::InternalFault(fault)),
        };

        let module = modules[plan.entry];
        let header = &plan.headers[plan.entry];
        let header_bytes = &module.source[..header.body_start.0];
        let mut is_known = true;
        if !document.world.as_ref().is_some_and(|world| {
            world.module == *module.name
                && *world.header == *header_bytes
                && world.imports.len() == imports.len()
                && world
                    .imports
                    .iter()
                    .zip(&imports)
                    .all(|(a, b)| Arc::ptr_eq(a, b))
        }) {
            is_known = false;
            document.world = None;
            document.forget_commands();
            run.replayed_declarations = document
                .imported
                .values()
                .map(|imported| imported.export.declarations.len())
                .sum();
            let started = contexts.start_module(
                &mut replay,
                plan.entry,
                EvaluationPresentation::Lean,
                true,
                &mut Meter::for_imports(limits.modules),
            )?;
            let start = match started.non_answer_for() {
                Ok(stopped) => return Ok(stopped),
                Err(start) => start,
            };
            document.world = Some(World {
                module: module.name.clone(),
                header: header_bytes.into(),
                imports,
                _ahead: World::read_tables(&start),
                start,
            });
        }
        let world = document
            .world
            .as_ref()
            .expect("made above if it was not there");
        let grammar = world.start.grammar.as_ref().expect("asked for");
        let body = grammar
            .enter(|| {
                execution::commands_from(module.source, header.body_start, module.source.len())
            })
            .map_err(|error| execution::parse_error(module.name, 0, header.body_start, error))?;
        let first = document.marks.first_to_run(document.unchanged(&body));
        let resumed = document.marks.go_back(first);
        document.source = module.source.into();
        document.commands = body
            .iter()
            .map(|(at, command)| at.0..at.0 + command.len())
            .collect();
        run.first_command = document.marks.command_index(first);
        let body = body[first..].to_vec();
        if body.is_empty() && is_known {
            run.reused_modules += 1;
        } else {
            run.elaborated_modules += 1;
        }
        if body.is_empty() {
            return Ok(Outcome::Complete(()));
        }

        let mut public = world
            .start
            .public
            .clone()
            .map(|engine| PublicWorld::new(module.name, engine, &mut meter, cancellation));
        let start = resumed.map(|(start, importers)| {
            if let (Some(public), Some(importers)) = (public.as_mut(), importers) {
                public.restore(importers);
            }
            start
        });
        let ran = ModuleRun {
            module,
            is_module: header.module_system,
            import_all_modules: &world.start.import_all_modules,
            options: self.options(),
            limits,
            presentation: EvaluationPresentation::Lean,
            recovers: true,
        }
        .execute(
            &world.start.engine,
            body,
            public.as_mut(),
            None,
            Some(observe),
            Some(Course {
                first,
                start,
                marks: Some(&mut document.marks),
                cancellation,
            }),
        )
        .map_err(|error| execution::source_error(module.name, error))?;
        Ok(ran.map_complete(|_| ()))
    }

    /// Run the source modules that the entry of the plan of `replay` imports, except for those that
    /// are what they were. What each is, in the order of the plan.
    fn run_imported(
        &self,
        document: &mut Document,
        replay: &mut contexts::ImportReplay<'_>,
        limits: SourceProgramLimits,
        meter: &mut Meter,
        cancellation: Option<&dyn CancellationProbe>,
        run: &mut DocumentRun,
    ) -> Result<Outcome<Vec<Arc<()>>>, SourceModuleCheckError> {
        let (plan, modules) = (replay.plan, replay.modules);
        let contexts = self.contexts().expect("asked for by the caller");
        let mut import_meter = Meter::for_imports(limits.modules);
        let mut stamps = Vec::new();
        for &index in plan.order.iter().filter(|index| **index != plan.entry) {
            if cancellation.is_some_and(CancellationProbe::is_cancelled) {
                return Ok(Outcome::Inconclusive(Inconclusive::cancelled(
                    "source-document/before-module",
                )));
            }
            let module = modules[index];
            let header = &plan.headers[index];
            let imports: Vec<_> = header
                .imports
                .iter()
                .filter(|name| modules.iter().any(|module| module.name == *name))
                .filter_map(|name| {
                    let imported = document.imported.get(name)?;
                    Some((name.clone(), Arc::clone(&imported.stamp)))
                })
                .collect();
            if let Some(known) = document.imported.get(module.name)
                && *known.source == *module.source
                && known.imports.len() == imports.len()
                && known
                    .imports
                    .iter()
                    .zip(&imports)
                    .all(|(a, b)| a.0 == b.0 && Arc::ptr_eq(&a.1, &b.1))
            {
                replay.insert(index, Arc::clone(&known.export));
                stamps.push(Arc::clone(&known.stamp));
                run.reused_modules += 1;
                run.commands += known.commands;
                run.theorems += known.theorems;
                continue;
            }
            let started = contexts.start_module(
                replay,
                index,
                EvaluationPresentation::Lean,
                true,
                &mut import_meter,
            )?;
            let start = match started.non_answer_for() {
                Ok(stopped) => return Ok(stopped),
                Err(start) => start,
            };
            let ran = execution::run_for_importers(
                module,
                header,
                start,
                self.options(),
                limits,
                meter,
                cancellation,
            )?;
            let ran = match ran.non_answer_for() {
                Ok(stopped) => return Ok(stopped),
                Err(ran) => ran,
            };
            let export = Arc::new(ran.export);
            let stamp = Arc::new(());
            replay.insert(index, Arc::clone(&export));
            stamps.push(Arc::clone(&stamp));
            run.elaborated_modules += 1;
            run.commands += ran.commands;
            run.theorems += ran.theorems;
            document.imported.insert(
                module.name.clone(),
                Imported {
                    source: module.source.into(),
                    imports,
                    export,
                    commands: ran.commands,
                    theorems: ran.theorems,
                    stamp,
                },
            );
        }
        document
            .imported
            .retain(|name, _| modules.iter().any(|module| module.name == name));
        Ok(Outcome::Complete(stamps))
    }
}
