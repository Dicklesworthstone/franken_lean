//! Reading, elaborating and checking theorems ahead of the command loop (plan §10.6, bet B4).
//!
//! The command loop runs a file's commands one after the other and is the only publisher. While it
//! works on one theorem, [`LookAhead`] has workers prepare the ones after it: a worker parses and
//! expands a theorem, elaborates it and has both admission seats check it against the environment
//! as it is now. When the loop reaches the theorem it takes that result instead of doing the work,
//! but only if the work would have come out the same:
//!
//! * the grammar, the scope and the number of the next macro scope are the same;
//! * everything the worker read of the environment reads the same now, and no name it looked for
//!   in vain has been declared since ([`fln_env::observation`]);
//! * each declaration's admission holds in the environment it is published in, which
//!   [`CheckedBefore`] decides.
//!
//! In every other case, and whenever the worker had anything but a clean success to report, the
//! loop does the work itself as if there had been no look-ahead. So neither the number of workers
//! nor their timing can change a result or a message (FL-INV-01).
//!
//! The loop itself looks only at the first tokens of a theorem to hand it out, and at its words to
//! guess which earlier theorems it uses. A wrong guess costs time, not a different result.
//!
//! That is how files without the module system are done; for `module` files see [`draft`]. Files
//! checked with imported macros and traced runs are left to the loop alone.
#![forbid(unsafe_code)]

pub(crate) mod draft;

use crate::source_check::grammar::{SourceGrammar, resolver};
use crate::source_check::scopes::Scopes;
use crate::source_records::may_name_equation_theorems;
use crate::{Budget, DefinitionFrontendError, Engine, EngineExecutionError, EngineExecutionLimits};
use fln_admission::EngineAdmissionLimits;
use fln_admission::snapshot::{CheckedBefore, SnapshotAdmission};
use fln_core::name::{LeafView, Name};
use fln_core::options::KVMap;
use fln_core::outcome::{InternalFault, Outcome};
use fln_elab::deprecations::{DeprecatedUse, UseSink};
use fln_elab::native::{NativeEvaluation, NativeEvaluator, NativeProvider};
use fln_elab::source::scope::SourceScope;
use fln_elab::source::scope::simp::lint::{SimpArgLintSink, SimpCallLint};
use fln_elab::source::{ElaboratedDeclaration, PublicInstance, TheoremStatement, TheoremWorlds};
use fln_env::constants::{AxiomVal, DefinitionSafety, DefinitionVal};
use fln_env::environment::Environment;
use fln_env::environment::draft::Correspondence;
use fln_env::observation::Observations;
use fln_kernel::Declaration;
use fln_parse::extensions::{ActiveGrammar, FileHistory, is_active_command_macro};
use fln_parse::{BytePos, ParsedSourceCommand};
use fln_syntax::tree::Syntax;
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, VecDeque};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::rc::Rc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, OnceLock, PoisonError};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

/// Elaboration recurses deeper than the kernel its budget is calibrated for. This is what the
/// front doors give the command loop's own thread.
const WORKER_STACK_BYTES: usize = 64 * 1024 * 1024;

/// Theorems prepared ahead for each worker. With fewer, workers run out of work whenever the loop
/// is busy with one command; with more, a change of the environment throws more of them away.
const PER_WORKER: usize = 4;

/// The threads that a file gets at once. All of them share the machine's memory, and each has to
/// read for itself some of what the others have read, so that more of them are only of use where
/// the loop would wait for the work they do.
const AT_FIRST: usize = 11;

/// What waited longer than this for a worker could have been done sooner.
const PATIENCE: Duration = Duration::from_millis(10);

static USED: AtomicU64 = AtomicU64::new(0);

/// How many theorems this process published from a worker's result. For tests: the look-ahead has
/// no other visible effect.
#[doc(hidden)]
pub fn used() -> u64 {
    USED.load(Ordering::Relaxed)
}

fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

/// What both seats have accepted of the command that this thread's loop is at, and how the
/// environment they saw relates to the loop's.
struct Checked {
    admissions: Vec<SnapshotAdmission>,
    both: Rc<Correspondence>,
}

thread_local! {
    /// One for each world that the command declares something in.
    static CHECKED: RefCell<Vec<Checked>> = const { RefCell::new(Vec::new()) };
}

/// `admit`, given what both seats have accepted of the command at hand. That it is of this command
/// is not relied on: [`CheckedBefore`] publishes nothing but the declarations it was made for.
pub(crate) fn with_checked<R>(admit: impl FnOnce(&[CheckedBefore<'_>]) -> R) -> R {
    CHECKED.with_borrow(|checked| {
        let before = checked.iter().map(|checked| CheckedBefore {
            admissions: &checked.admissions,
            both: &checked.both,
        });
        admit(&before.collect::<Vec<_>>())
    })
}

/// A declaration as it was elaborated, and how the importers of a `module` file see it.
#[derive(Clone)]
pub(crate) struct Candidate {
    pub(crate) elaborated: ElaboratedDeclaration,
    pub(crate) proof_valued: bool,
    /// Whether they see nothing but the statement.
    pub(crate) hidden_body: bool,
}

impl From<PublicInstance> for Candidate {
    fn from(instance: PublicInstance) -> Self {
        Self {
            proof_valued: instance.proof_valued,
            hidden_body: instance.hidden_body,
            elaborated: ElaboratedDeclaration {
                declaration: instance.declaration,
                auxiliary_declarations: instance.auxiliary_declarations,
                auxiliary_visibility: instance.auxiliary_visibility,
                equation_info: instance.equation_info,
                matchers: instance.matchers,
                compiled_value: instance.compiled_value,
                compiled_sunfold: instance.compiled_sunfold,
                local_functions: instance.local_functions,
                local_function_reducibilities: instance.local_function_reducibilities,
                local_function_equations: instance.local_function_equations,
                irreducible: instance.irreducible,
                noncomputable: instance.noncomputable,
            },
        }
    }
}

/// What the loop is going to have admitted for a command, in order.
#[derive(Default)]
struct Declarations {
    own: Vec<Declaration>,
    /// In the world that importers see, and whether it is there for what comes after it. A proof
    /// is only checked there.
    exposed: Vec<(Declaration, bool)>,
}

/// The admissions of [`Declarations`], as far as both seats accepted them.
#[derive(Default)]
struct Admissions {
    own: Vec<SnapshotAdmission>,
    exposed: Vec<SnapshotAdmission>,
}

/// What the loop publishes a theorem from.
pub(crate) struct Ready {
    pub(crate) elaborated: ElaboratedDeclaration,
    /// Whether the declaration mentions `sorryAx`. `None` if that could not be found out.
    pub(crate) uses_sorry: Option<bool>,
}

/// A theorem as the loop would read it.
pub(crate) struct Read {
    pub(crate) written: ParsedSourceCommand,
    /// With its macros expanded.
    pub(crate) expanded: ParsedSourceCommand,
    /// Whether it may use deprecated syntax.
    pub(crate) uses_deprecated: bool,
    /// Whether it may name an equation theorem that is not declared yet.
    pub(crate) names_equations: bool,
    /// The last macro scope taken before it was expanded, and after.
    scopes: (u64, u64),
}

impl Read {
    /// The last macro scope taken once the loop has made this expansion its own.
    pub(crate) fn last_macro_scope(&self) -> u64 {
        self.scopes.1
    }
}

/// A declaration elaborated without an error, and what that reported besides its result.
struct Elaborated {
    candidate: Candidate,
    /// See [`Ready::uses_sorry`].
    uses_sorry: Option<bool>,
    deprecations: Vec<Vec<DeprecatedUse>>,
    lint: Vec<SimpCallLint>,
}

/// What a worker found out about one theorem, and what it read of the environment for it.
struct Prepared {
    read: Read,
    elaborated: Option<(Elaborated, Admissions)>,
    /// Whether it was only read because it was not to be elaborated yet.
    unfinished: bool,
    snapshot: Environment,
    observations: Arc<Observations>,
}

struct Work {
    source: Arc<[u8]>,
    grammar: Arc<ActiveGrammar>,
    deprecated: Arc<HashMap<Name, usize>>,
    /// The last macro scope taken before the command, if that is known.
    last_scope: Option<u64>,
    /// Whether to go on once it is read. Otherwise that tells how many macro scopes it takes.
    elaborate: bool,
    place: Place,
}

/// Where a theorem is elaborated.
struct Place {
    engine: Engine,
    scope: Arc<SourceScope>,
    /// Where its statement is elaborated if that is another place: for a public theorem of a
    /// `module` file, the world that importers see.
    public: Option<(Engine, Arc<SourceScope>)>,
    /// Whether importers only see the type of what is defined here.
    hides_body: bool,
    options: KVMap,
    limits: EngineAdmissionLimits,
    /// Whether the loop recovers from an error in the proof.
    recovery: bool,
}

/// `native_decide` belongs to the command that asks for it: its run may print, and it counts
/// against that command's limits. A theorem that asks here is left to the loop.
struct NotHere(AtomicBool);

impl NativeEvaluator for NotHere {
    fn evaluate_bool(&self, _: &DefinitionVal) -> NativeEvaluation {
        self.0.store(true, Ordering::Relaxed);
        NativeEvaluation::InternalFault(InternalFault::new(
            "FL-INV-07",
            "native evaluation ahead of its command",
        ))
    }
}

/// The evaluator of whoever only works ahead.
pub(crate) fn not_here() -> NativeProvider {
    NativeProvider(Arc::new(NotHere(AtomicBool::new(false))))
}

impl Work {
    /// The theorem as written and expanded. `None` if it is no ordinary theorem, or one in which
    /// there is an error.
    fn read(&self, environment: &Environment) -> Option<Read> {
        if !matches!(fln_parse::command_scope::parse(&self.source), Ok(None)) {
            return None;
        }
        let written = fln_parse::parse_source_command(&self.source).ok()?;
        if !fln_elab::source::is_theorem(written.syntax())
            || is_active_command_macro(written.syntax())
        {
            return None;
        }
        let mut uses_deprecated = false;
        let visited = self
            .grammar
            .visit_syntax_uses(written.syntax(), |node, _, _| {
                uses_deprecated |= node
                    .kind()
                    .is_some_and(|kind| self.deprecated.contains_key(kind));
                !uses_deprecated
            });
        let scope = &self.place.scope;
        let expanded =
            SourceGrammar::expand_command(written.clone(), resolver(environment, scope)).ok()?;
        let names_equations = may_name_equation_theorems(&self.source)
            && !fln_elab::source::equation_theorems::requests(
                &[expanded.syntax()],
                environment,
                scope,
                self.place.limits.kernel,
            )
            .is_ok_and(|requests| requests.is_empty());
        fln_elab::source::is_theorem(expanded.syntax()).then_some(Read {
            written,
            expanded,
            uses_deprecated: uses_deprecated || visited.is_err(),
            names_equations,
            scopes: (0, 0),
        })
    }

    /// `None` if the theorem cannot even be read. `taken` learns how many macro scopes it takes.
    fn run(&self, taken: &OnceLock<u64>) -> Option<Box<Prepared>> {
        let (environment, observations) = self.place.engine.environment.observed();
        let last = self.last_scope.unwrap_or(0);
        let (read, after) = self.grammar.rehearse(last, || self.read(&environment));
        let mut read = read?;
        let _ = taken.set(after - last);
        read.scopes = (last, after);
        let syntax = read.expanded.syntax();
        // These take another route through the loop than a theorem that is only published.
        let is_plain = !fln_elab::source::scope::simp::defeq::direct_rfl(syntax)
            && !fln_elab::source::trace::may_emit_trace(syntax, &self.place.scope.options);
        // Without its numbers an expansion that has numbers is not the loop's.
        let goes_on = self.elaborate && (after == last || self.last_scope.is_some());
        let elaborated = if is_plain && goes_on {
            let elaborated = self.place.elaborate(syntax, environment, None);
            elaborated.map(|elaborated| {
                let declarations = self.place.declarations(&elaborated.candidate);
                (elaborated, self.place.check(declarations))
            })
        } else {
            None
        };
        Some(Box::new(Prepared {
            read,
            elaborated,
            unfinished: is_plain && !goes_on,
            snapshot: self.place.engine.environment.clone(),
            observations,
        }))
    }
}

/// The engines and scopes of a [`Place`] for one elaboration.
struct Worlds {
    private: (Engine, SourceScope),
    public: Option<(Engine, SourceScope)>,
    native: Arc<NotHere>,
    lint: SimpArgLintSink,
}

impl Worlds {
    /// Whether the elaboration wanted to run a program.
    fn asks_for_a_run(&self) -> bool {
        self.native.0.load(Ordering::Relaxed)
    }
}

/// What the theorem `syntax` states, if there is no error in that. With a `public` world it is a
/// theorem of a `module` file that importers see.
fn state(
    syntax: &Syntax,
    (environment, scope): (&Environment, &SourceScope),
    public: Option<(&Environment, &SourceScope)>,
    kernel: Budget,
) -> Option<TheoremStatement> {
    let statement = match public {
        Some((public, public_scope)) => fln_elab::source::public_theorem_statement(
            syntax,
            &TheoremWorlds {
                public,
                private: environment,
                public_scope,
                private_scope: scope,
            },
            kernel,
        ),
        None => fln_elab::source::theorem_statement(syntax, environment, kernel, scope),
    };
    statement.ok()
}

impl Place {
    /// The environments are those of the engines, each recording what is read of it. `None` if
    /// there is not one for each engine.
    fn worlds(&self, environment: Environment, public: Option<Environment>) -> Option<Worlds> {
        let native = Arc::new(NotHere(AtomicBool::new(false)));
        let lint = SimpArgLintSink::new();
        let prepare = |scope: &SourceScope| {
            let mut scope = scope.clone();
            scope.native = Some(NativeProvider(native.clone()));
            if scope.simp_arg_lint.is_some() {
                scope.simp_arg_lint = Some(lint.clone());
            }
            scope
        };
        let mut observed = self.engine.clone();
        observed.environment = environment;
        let mut scope = prepare(&self.scope);
        scope.computability = observed.computability_provider();
        let public = match (&self.public, public) {
            (None, None) => None,
            (Some((engine, scope)), Some(environment)) => {
                let mut engine = engine.clone();
                engine.environment = environment;
                let mut scope = prepare(scope);
                scope.computability = Some(engine.public_computability_provider(&observed));
                scope.private_names = Some(observed.environment.clone());
                Some((engine, scope))
            }
            _ => return None,
        };
        Some(Worlds {
            private: (observed, scope),
            public,
            native,
            lint,
        })
    }

    /// `None` for everything but a clean success. The environments are as for [`Self::worlds`].
    fn elaborate(
        &self,
        syntax: &Syntax,
        environment: Environment,
        public: Option<Environment>,
    ) -> Option<Elaborated> {
        let worlds_here = self.worlds(environment, public)?;
        let (observed, scope) = &worlds_here.private;
        let deprecations = UseSink::install();
        let (mut proof_valued, mut hidden_body) = (false, self.hides_body);
        let elaborated = if let Some((public, public_scope)) = &worlds_here.public {
            use fln_elab::source as elab;
            let worlds = TheoremWorlds {
                public: public.environment(),
                private: observed.environment(),
                public_scope,
                private_scope: scope,
            };
            let kernel = self.limits.kernel;
            if elab::is_theorem(syntax) {
                (proof_valued, hidden_body) = (true, true);
                elab::elaborate_public_theorem(syntax, &worlds, kernel).ok()?
            } else if elab::is_instance(syntax) {
                let instance = elab::elaborate_public_instance(syntax, &worlds, kernel).ok()?;
                let instance = Candidate::from(instance);
                (proof_valued, hidden_body) = (instance.proof_valued, instance.hidden_body);
                instance.elaborated
            } else {
                elab::elaborate_public_definition(syntax, &worlds, kernel).ok()?
            }
        } else if self.recovery {
            match fln_elab::source::elaborate_definition_with_body_recovery(
                syntax,
                observed.environment(),
                self.limits.kernel,
                scope,
                recovers,
            ) {
                Ok((elaborated, None)) => elaborated,
                _ => return None,
            }
        } else {
            fln_elab::elaborate_definition_with_effects_in_scope_with_budget(
                syntax,
                observed.environment(),
                self.limits.kernel,
                scope,
            )
            .ok()?
        };
        if worlds_here.asks_for_a_run() {
            return None;
        }
        Some(Elaborated {
            uses_sorry: crate::source_execution::uses_sorry(&elaborated.declaration).ok(),
            candidate: Candidate {
                elaborated,
                proof_valued,
                hidden_body,
            },
            deprecations: deprecations.take_published(),
            lint: worlds_here.lint.take(),
        })
    }

    /// What the loop is going to have admitted for `candidate`. Where this guess is wrong, the
    /// loop has the declaration checked itself.
    fn declarations(&self, candidate: &Candidate) -> Declarations {
        let is_hidden_data =
            self.public.is_some() && candidate.hidden_body && !candidate.proof_valued;
        let hidden = is_hidden_data.then(|| candidate.elaborated.clone().without_matchers());
        let elaborated = hidden.as_ref().unwrap_or(&candidate.elaborated);
        let matchers = elaborated.matchers.iter().flat_map(|matcher| {
            let definitions = matcher.sparse_cases.iter().chain(&matcher.declaration);
            definitions.cloned().map(Declaration::Defn)
        });
        let matchers: Vec<_> = matchers.collect();
        let auxiliaries = &elaborated.auxiliary_declarations;
        let owner = &elaborated.declaration;
        let exposed = if self.public.is_none() || candidate.proof_valued && !candidate.hidden_body {
            Vec::new()
        } else if candidate.hidden_body {
            interface(owner)
                .map(|owner| (owner, true))
                .into_iter()
                .collect()
        } else {
            let matchers = matchers.iter().map(|matcher| (matcher.clone(), true));
            let auxiliaries = auxiliaries.iter().flat_map(|part| match part {
                Declaration::Defn(_) => [Some((part.clone(), true)), None],
                proof => {
                    let interface = interface(proof).map(|interface| (interface, true));
                    [Some((proof.clone(), false)), interface]
                }
            });
            matchers
                .chain(auxiliaries.flatten())
                .chain([(owner.clone(), true)])
                .collect()
        };
        let own = matchers.into_iter().chain(auxiliaries.iter().cloned());
        Declarations {
            own: own.chain([owner.clone()]).collect(),
            exposed,
        }
    }

    /// Have both seats look at `declarations`, each in the world where the loop declares it.
    fn check(&self, declarations: Declarations) -> Admissions {
        let Declarations { own, exposed } = declarations;
        let own = own.into_iter().map(|declaration| (declaration, true));
        Admissions {
            own: self.admissions(&self.engine, own),
            exposed: self.public.as_ref().map_or_else(Vec::new, |(public, _)| {
                self.admissions(public, exposed.into_iter())
            }),
        }
    }

    /// The admissions of `declarations`, one after the other, up to the first that has none. Each
    /// is there for the ones after it if it says so.
    fn admissions(
        &self,
        engine: &Engine,
        declarations: impl Iterator<Item = (Declaration, bool)>,
    ) -> Vec<SnapshotAdmission> {
        let mut engine = engine.admitted();
        let mut admissions = Vec::new();
        let mut declarations = declarations.peekable();
        while let Some((declaration, stays)) = declarations.next() {
            let again = (stays && declarations.peek().is_some()).then(|| declaration.clone());
            let Some(admission) =
                SnapshotAdmission::check(&engine, declaration, &self.options, self.limits)
            else {
                break;
            };
            admissions.push(admission);
            let Some(declaration) = again else {
                continue;
            };
            let before = CheckedBefore {
                admissions: admissions.last().map_or(&[], std::slice::from_ref),
                both: &Correspondence::new(&engine.environment),
            };
            let Ok(Outcome::Complete(published)) = engine.admit_declaration_checked_before(
                declaration,
                &self.options,
                self.limits,
                &[before],
            ) else {
                break;
            };
            engine = published.engine;
        }
        admissions
    }
}

/// What importers see of `declaration` if its value is hidden from them.
fn interface(declaration: &Declaration) -> Option<Declaration> {
    let (base, is_unsafe) = match declaration {
        Declaration::Thm(theorem) => (&theorem.base, false),
        Declaration::Axiom(axiom) => (&axiom.base, axiom.is_unsafe),
        Declaration::Opaque(opaque) => (&opaque.base, opaque.is_unsafe),
        Declaration::Defn(definition) if definition.safety != DefinitionSafety::Partial => (
            &definition.base,
            definition.safety == DefinitionSafety::Unsafe,
        ),
        _ => return None,
    };
    Some(Declaration::Axiom(AxiomVal {
        base: base.clone(),
        is_unsafe,
    }))
}

/// The errors after which the loop replaces a declaration's body and goes on.
pub(crate) fn recovers(error: &fln_elab::NatDefinitionElabError) -> bool {
    crate::source_check::classify(&EngineExecutionError::Frontend(
        DefinitionFrontendError::Elaborate(error.clone()),
    ))
    .2 == 1
}

enum TaskState<W, R> {
    Waiting(Box<W>),
    Running,
    Done(Option<Box<R>>),
}

/// Something one worker does, unless it is taken back before anybody has begun.
struct Task<W, R> {
    state: Mutex<TaskState<W, R>>,
    done: Condvar,
    offered: Instant,
    /// How long it then waited for a worker.
    queued: OnceLock<Duration>,
}

impl<W, R> Task<W, R> {
    fn new(state: TaskState<W, R>) -> Self {
        Self {
            state: Mutex::new(state),
            done: Condvar::new(),
            offered: Instant::now(),
            queued: OnceLock::new(),
        }
    }

    /// Without `work` it is done, and there is no result.
    fn of(work: Option<Box<W>>) -> Self {
        Self::new(work.map_or(TaskState::Done(None), TaskState::Waiting))
    }

    /// It is already done.
    fn finished(result: R) -> Self {
        Self::new(TaskState::Done(Some(Box::new(result))))
    }

    /// Whether it is not done, and might be with more workers.
    fn is_late(&self) -> bool {
        match &*lock(&self.state) {
            TaskState::Waiting(_) => true,
            TaskState::Running => self.queued.get().is_some_and(|queued| *queued > PATIENCE),
            TaskState::Done(_) => false,
        }
    }

    /// `then` sees the result before anybody else does.
    fn run(&self, make: impl FnOnce(W) -> Option<Box<R>>, then: impl FnOnce(Option<&R>)) {
        let work = {
            let mut state = lock(&self.state);
            match std::mem::replace(&mut *state, TaskState::Running) {
                TaskState::Waiting(work) => {
                    let _ = self.queued.set(self.offered.elapsed());
                    work
                }
                other => {
                    *state = other;
                    return;
                }
            }
        };
        // The loop meets the same panic when it does the work itself.
        let result = catch_unwind(AssertUnwindSafe(|| make(*work))).unwrap_or(None);
        then(result.as_deref());
        *lock(&self.state) = TaskState::Done(result);
        self.done.notify_all();
    }

    /// What `see` makes of the result, waiting for it if a worker is at it. There is none if
    /// nobody has begun, or if [`Self::finish`] has taken it.
    fn look<T>(&self, see: impl FnOnce(Option<&R>) -> T) -> T {
        let mut state = lock(&self.state);
        while matches!(&*state, TaskState::Running) {
            state = self
                .done
                .wait(state)
                .unwrap_or_else(PoisonError::into_inner);
        }
        match &*state {
            TaskState::Done(result) => see(result.as_deref()),
            TaskState::Waiting(_) | TaskState::Running => see(None),
        }
    }

    /// Nobody wants the result any more.
    fn withdraw(&self) {
        let mut state = lock(&self.state);
        if matches!(&*state, TaskState::Waiting(_)) {
            *state = TaskState::Done(None);
        }
    }

    /// The result, waiting for it if a worker is at it. Work nobody has begun is taken back: the
    /// loop would only wait for a worker to start on what it can do now.
    fn finish(&self) -> Option<Box<R>> {
        let mut state = lock(&self.state);
        loop {
            match std::mem::replace(&mut *state, TaskState::Done(None)) {
                TaskState::Waiting(_) => return None,
                TaskState::Done(result) => return result,
                TaskState::Running => {
                    *state = TaskState::Running;
                    state = self
                        .done
                        .wait(state)
                        .unwrap_or_else(PoisonError::into_inner);
                }
            }
        }
    }
}

/// What a worker takes from the queue.
trait Run: Send + Sync {
    fn run(&self);
}

struct Job {
    task: Task<Work, Prepared>,
    /// [`Work::last_scope`].
    last_scope: Option<u64>,
    /// How many macro scopes the theorem takes, once it has been read.
    taken: OnceLock<u64>,
    /// [`Prepared::unfinished`], once it is done.
    unfinished: AtomicBool,
    /// Whether it is done.
    finished: AtomicBool,
}

impl Job {
    fn of(work: Option<Box<Work>>) -> Self {
        Self {
            last_scope: work.as_ref().and_then(|work| work.last_scope),
            task: Task::of(work),
            taken: OnceLock::new(),
            unfinished: AtomicBool::new(false),
            finished: AtomicBool::new(false),
        }
    }

    /// Whether another job would get further, now that `last` is the last macro scope before the
    /// theorem if that is known, and it may be elaborated if it is `free`.
    fn is_worth_another(&self, last: Option<u64>, free: bool) -> bool {
        let Some(&taken) = self.taken.get() else {
            return false;
        };
        if self.unfinished.load(Ordering::Acquire) {
            free && (taken == 0 || last.is_some())
        } else {
            // The theorems before it took other numbers than they did in rehearsal.
            taken > 0 && last.is_some() && self.last_scope.is_some() && self.last_scope != last
        }
    }

    /// Whether no other job will ever [get further](Self::is_worth_another).
    fn is_settled(&self) -> bool {
        self.finished.load(Ordering::Acquire)
            && !self.unfinished.load(Ordering::Acquire)
            && self.taken.get().is_none_or(|&taken| taken == 0)
    }
}

impl Run for Job {
    fn run(&self) {
        self.task.run(
            |work| work.run(&self.taken),
            |prepared| {
                if prepared.is_some_and(|prepared| prepared.unfinished) {
                    self.unfinished.store(true, Ordering::Release);
                }
                self.finished.store(true, Ordering::Release);
            },
        );
    }
}

#[derive(Default)]
struct Queue {
    /// What the draft needs before anybody needs a proof, by the command that it is about. The
    /// draft comes to the first of them first.
    needed: BTreeMap<usize, Arc<dyn Run>>,
    jobs: VecDeque<Arc<dyn Run>>,
    /// What the loop has no more use for. The next worker that takes a job frees it first.
    spent: Vec<Box<dyn Send>>,
    idle: usize,
    closed: bool,
}

#[derive(Default)]
struct Shared {
    queue: Mutex<Queue>,
    ready: Condvar,
}

impl Queue {
    fn next(&mut self) -> Option<Arc<dyn Run>> {
        let needed = self.needed.pop_first().map(|(_, job)| job);
        needed.or_else(|| self.jobs.pop_front())
    }
}

impl Shared {
    fn free_later(&self, spent: impl Send + 'static) {
        lock(&self.queue).spent.push(Box::new(spent));
    }

    fn work(&self) {
        let mut queue = lock(&self.queue);
        loop {
            if queue.closed {
                return;
            }
            if let Some(job) = queue.next() {
                let spent = std::mem::take(&mut queue.spent);
                drop(queue);
                drop(spent);
                job.run();
                queue = lock(&self.queue);
            } else {
                queue.idle += 1;
                queue = self
                    .ready
                    .wait(queue)
                    .unwrap_or_else(PoisonError::into_inner);
                queue.idle -= 1;
            }
        }
    }
}

/// Threads that live as long as the command stream, started as work for them arrives.
struct Pool {
    shared: Arc<Shared>,
    threads: Vec<JoinHandle<()>>,
    most: usize,
    /// How many threads are enough, as far as the loop has [found](Self::needs).
    enough: usize,
    /// What the command loop's thread had read when the first of them started.
    known: Option<Arc<(fln_elab::warm::Tables, FileHistory)>>,
}

/// A value that a worker frees once the loop has no more use for it. What a worker has built is in
/// that worker's part of the machine's memory, and the loop would have to fetch it to free it.
pub(crate) struct FreedLater<T: Send + 'static> {
    /// Until it is dropped.
    value: Option<T>,
    /// Who frees it, unless whoever drops it does.
    workers: Option<Arc<Shared>>,
}

impl<T: Send + 'static> FreedLater<T> {
    pub(crate) fn into_inner(mut self) -> T {
        self.value.take().expect("a value is only taken once")
    }
}

impl<T: Send + 'static> From<T> for FreedLater<T> {
    fn from(value: T) -> Self {
        Self {
            value: Some(value),
            workers: None,
        }
    }
}

impl<T: Send + 'static> std::ops::Deref for FreedLater<T> {
    type Target = T;

    fn deref(&self) -> &T {
        self.value.as_ref().expect("a value is only taken once")
    }
}

impl<T: Send + 'static> Drop for FreedLater<T> {
    fn drop(&mut self) {
        if let (Some(value), Some(workers)) = (self.value.take(), &self.workers) {
            workers.free_later(value);
        }
    }
}

impl Pool {
    fn new(most: usize) -> Self {
        Self {
            shared: Arc::default(),
            threads: Vec::new(),
            most,
            enough: most.min(AT_FIRST),
            known: None,
        }
    }

    fn free_later(&self, spent: impl Send + 'static) {
        self.shared.free_later(spent);
    }

    fn submit(&mut self, job: Arc<dyn Run>) {
        self.add(|queue| queue.jobs.push_back(job));
    }

    /// The same for what the draft needs of `command`. One that it had handed out before for this
    /// command is of no use any more.
    fn submit_needed(&mut self, command: usize, job: Arc<dyn Run>) {
        self.add(|queue| {
            queue.needed.insert(command, job);
        });
    }

    fn add(&mut self, add: impl FnOnce(&mut Queue)) {
        let waiting = {
            let mut queue = lock(&self.shared.queue);
            add(&mut queue);
            queue.needed.len() + queue.jobs.len() > queue.idle
        };
        self.shared.ready.notify_one();
        if waiting && self.threads.len() < self.enough {
            self.start();
        }
    }

    /// The loop is about to ask for the result of `task`. If that is late because nobody was free
    /// for it, there are too few threads.
    fn needs<W, R>(&mut self, task: &Task<W, R>) {
        if self.enough == self.most || !task.is_late() {
            return;
        }
        self.enough = self.most.min(self.enough + self.enough.div_ceil(2));
        let waiting = {
            let queue = lock(&self.shared.queue);
            (queue.needed.len() + queue.jobs.len()).saturating_sub(queue.idle)
        };
        for _ in 0..waiting.min(self.enough - self.threads.len()) {
            self.start();
        }
    }

    fn start(&mut self) {
        let shared = Arc::clone(&self.shared);
        let known = Arc::clone(self.known.get_or_insert_with(|| {
            Arc::new((
                fln_elab::warm::Tables::of_this_thread(),
                FileHistory::of_this_thread(),
            ))
        }));
        // Without a thread the job waits for another one, or the loop takes it back.
        if let Ok(thread) = std::thread::Builder::new()
            .name("fln-ahead".to_owned())
            .stack_size(WORKER_STACK_BYTES)
            .spawn(move || {
                let (tables, history) = &*known;
                tables.install();
                history.enter(|| shared.work());
            })
        {
            self.threads.push(thread);
        }
    }
}

impl Drop for Pool {
    fn drop(&mut self) {
        {
            let mut queue = lock(&self.shared.queue);
            queue.closed = true;
            queue.needed.clear();
            queue.jobs.clear();
        }
        self.shared.ready.notify_all();
        for thread in self.threads.drain(..) {
            let _ = thread.join();
        }
    }
}

struct Entry {
    index: usize,
    source: Arc<[u8]>,
    /// The last component of the declared name.
    declares: String,
    /// The last command before this one that declares a name this one has among its words.
    waits_for: Option<usize>,
    recovery: bool,
    scope: Arc<SourceScope>,
    job: Option<Arc<Job>>,
    /// [`Job::taken`] and [`Job::is_settled`] when the loop last asked. The loop goes over the run
    /// before every command, and what a worker writes is slow to read from here.
    taken: Option<u64>,
    settled: bool,
}

impl Drop for Entry {
    fn drop(&mut self) {
        if let Some(job) = &self.job {
            job.task.withdraw();
        }
    }
}

/// What the loop knows at the top of a command, the same for every command of a run.
pub(crate) struct Position<'a> {
    pub(crate) engine: &'a Engine,
    pub(crate) scopes: &'a Scopes,
    pub(crate) grammar: &'a SourceGrammar,
    pub(crate) options: &'a KVMap,
    pub(crate) limits: EngineExecutionLimits,
    /// Whether the loop recovers from an error in a theorem's proof.
    pub(crate) recovery: bool,
}

/// The theorem the loop has read but not elaborated.
struct Current {
    index: usize,
    recovery: bool,
    scope: Arc<SourceScope>,
    elaborated: (Elaborated, Admissions),
    snapshot: Environment,
    observations: Arc<Observations>,
    /// Where they were found to hold.
    holds_in: Environment,
}

/// What the whole of a run is read with.
#[derive(Clone)]
struct Grammar {
    active: Arc<ActiveGrammar>,
    deprecated: Arc<HashMap<Name, usize>>,
}

impl Grammar {
    fn is(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.active, &other.active) && Arc::ptr_eq(&self.deprecated, &other.deprecated)
    }
}

/// A run of consecutive theorems, from the one the loop is at.
pub(crate) struct LookAhead {
    pool: Pool,
    run: VecDeque<Entry>,
    grammar: Option<Grammar>,
    /// By the last component of its name, the last theorem of the run that declares it.
    declared: HashMap<String, usize>,
    current: Option<Current>,
}

impl LookAhead {
    /// `None` without workers.
    pub(crate) fn new(workers: usize) -> Option<Self> {
        (workers > 0).then(|| Self {
            pool: Pool::new(workers),
            run: VecDeque::new(),
            grammar: None,
            declared: HashMap::new(),
            current: None,
        })
    }

    /// The loop is about to start on the top-level command `index`, the first of `commands`, which
    /// goes on with those after it. Give the workers what can be prepared now.
    ///
    /// The command as the loop would read it, if a worker has read it.
    pub(crate) fn advance<'s>(
        &mut self,
        index: usize,
        commands: impl Iterator<Item = (usize, BytePos, &'s [u8])>,
        at: &Position<'_>,
    ) -> Option<Read> {
        for checked in CHECKED.take() {
            self.pool.free_later(checked.admissions);
        }
        self.extend(index, commands, at);
        self.read(index, at)
    }

    /// `value`, to be freed by a worker.
    pub(crate) fn freed_later<T: Send + 'static>(&self, value: T) -> FreedLater<T> {
        FreedLater {
            value: Some(value),
            workers: Some(Arc::clone(&self.pool.shared)),
        }
    }

    fn clear(&mut self) {
        self.run.clear();
        self.declared.clear();
    }

    fn extend<'s>(
        &mut self,
        index: usize,
        commands: impl Iterator<Item = (usize, BytePos, &'s [u8])>,
        at: &Position<'_>,
    ) {
        while let Some(entry) = self.run.pop_front_if(|entry| entry.index < index) {
            if self.declared.get(&entry.declares) == Some(&entry.index) {
                self.declared.remove(&entry.declares);
            }
        }
        let grammar = Grammar {
            active: at.grammar.active(),
            deprecated: Arc::clone(at.grammar.deprecated_kinds()),
        };
        if self.run.front().is_none_or(|entry| entry.index != index)
            || !self
                .grammar
                .as_ref()
                .is_some_and(|of_run| of_run.is(&grammar))
        {
            self.clear();
        }
        // The number that the next entry's expansion starts from.
        let mut last = Some(at.grammar.last_macro_scope());
        for position in 0..self.run.len() {
            if !self.run[position].settled {
                self.dispatch(position, index, last, &grammar, at);
                let entry = &mut self.run[position];
                if let Some(job) = &entry.job {
                    entry.settled = job.is_settled();
                    entry.taken = job.taken.get().copied();
                }
            }
            let taken = self.run[position].taken;
            last = last.zip(taken).map(|(last, taken)| last + taken);
        }
        // While the loop waits for a theorem that takes much longer than others, the workers go on.
        let window = PER_WORKER * self.pool.most + 2;
        for (next, offset, source) in commands.skip(self.run.len()) {
            if self.run.len() >= window {
                break;
            }
            let Some(entry) = self.entry(next, offset, source, at) else {
                break;
            };
            self.declared.insert(entry.declares.clone(), entry.index);
            self.run.push_back(entry);
            self.dispatch(self.run.len() - 1, index, last, &grammar, at);
            // The loop reads its own command, and may not have got to that.
            last = None;
        }
        self.grammar = Some(grammar);
    }

    /// `None` for a command that no worker is to look at.
    fn entry(
        &self,
        index: usize,
        offset: BytePos,
        source: &[u8],
        at: &Position<'_>,
    ) -> Option<Entry> {
        let source = std::str::from_utf8(source).ok()?;
        let declares = theorem_name(source)?.to_owned();
        // What is prepared here does not record that it looked for new constants of this name.
        if fln_elab::eliminator_tags::is_smart_unfolding(&Name::from_components(
            [declares.as_str()],
        )) || at.scopes.current.exports_declaration()
        {
            return None;
        }
        let mut scope = at.scopes.current.clone();
        scope.source_site = scope
            .source_site
            .as_ref()
            .map(|site| site.at_offset(offset));
        if at
            .engine
            .environment()
            .contains(&Name::from_components(["sorryAx"]))
            && crate::unused_variables::linter_value(&scope.options, &["linter", "unusedSimpArgs"])
        {
            scope.simp_arg_lint = Some(SimpArgLintSink::new());
        }
        Some(Entry {
            index,
            waits_for: words(source)
                .filter_map(|word| self.declared.get(word).copied())
                .max(),
            declares,
            recovery: at.recovery,
            scope: Arc::new(scope),
            source: source.as_bytes().into(),
            job: None,
            taken: None,
            settled: false,
        })
    }

    /// Hand the entry at `position` to a worker, unless one has it who gets as far as is possible
    /// now. The loop does `current` itself.
    fn dispatch(
        &mut self,
        position: usize,
        current: usize,
        last_scope: Option<u64>,
        grammar: &Grammar,
        at: &Position<'_>,
    ) {
        let entry = &mut self.run[position];
        let free = entry.waits_for.is_none_or(|index| index < current);
        if entry.index == current
            || entry
                .job
                .as_ref()
                .is_some_and(|job| !job.is_worth_another(last_scope, free))
        {
            return;
        }
        let job = Arc::new(Job::of(Some(Box::new(Work {
            source: Arc::clone(&entry.source),
            grammar: Arc::clone(&grammar.active),
            deprecated: Arc::clone(&grammar.deprecated),
            last_scope,
            elaborate: free,
            place: Place {
                engine: at.engine.clone(),
                scope: Arc::clone(&entry.scope),
                public: None,
                hides_body: false,
                options: at.options.clone(),
                limits: at.limits.admission(),
                recovery: entry.recovery,
            },
        }))));
        entry.job = Some(Arc::clone(&job));
        self.pool.submit(job);
    }

    /// Command `index` as a worker read it, if the loop would read it the same now.
    fn read(&mut self, index: usize, at: &Position<'_>) -> Option<Read> {
        if let Some(Current {
            snapshot,
            observations,
            holds_in,
            ..
        }) = self.current.take()
        {
            self.pool.free_later((snapshot, observations, holds_in));
        }
        let entry = self.run.front_mut().filter(|entry| entry.index == index)?;
        let job = entry.job.take()?;
        let (scope, now) = (&*entry.scope, &at.scopes.current);
        if *scope != *now || scope.source_site != now.source_site {
            job.task.withdraw();
            return None;
        }
        self.pool.needs(&job.task);
        let Prepared {
            read,
            elaborated,
            unfinished: _,
            snapshot,
            observations,
        } = *job.task.finish()?;
        let environment = at.engine.environment();
        let (last, after) = read.scopes;
        if (last != after && last != at.grammar.last_macro_scope())
            || !environment.answers_as(&snapshot, &observations)
        {
            self.pool
                .free_later((read, elaborated, snapshot, observations));
            return None;
        }
        // Its name was guessed from the text. If that was wrong, others may have been prepared that
        // should not have been, or too soon.
        if declared(read.expanded.syntax()).as_ref() != Some(&entry.declares) {
            self.clear();
            return Some(read);
        }
        self.current = elaborated.map(|elaborated| Current {
            index,
            recovery: entry.recovery,
            scope: Arc::clone(&entry.scope),
            elaborated,
            snapshot,
            observations,
            holds_in: environment.clone(),
        });
        Some(read)
    }

    /// What a worker made of the command `index`, which the loop has [read](Self::advance) as the
    /// worker did, if elaborating it in `scope` now would give the same. What the elaboration
    /// reported besides its result has then been reported on this thread, to the installed sink and
    /// `scope`'s collector.
    pub(crate) fn take(
        &mut self,
        index: usize,
        scope: &SourceScope,
        environment: &Environment,
        recovery: bool,
    ) -> Option<Ready> {
        let current = self
            .current
            .take_if(|current| current.index == index && current.recovery == recovery)?;
        // The loop has declared the equation theorems that the command names, if there are any.
        let holds = environment.has_same_snapshot(&current.holds_in)
            || environment.answers_as(&current.snapshot, &current.observations);
        let same_scope = *current.scope == *scope
            && current.scope.source_site == scope.source_site
            && current.scope.simp_arg_lint.is_some() == scope.simp_arg_lint.is_some();
        let (elaborated, admissions) = current.elaborated;
        let Elaborated {
            candidate,
            uses_sorry,
            deprecations,
            lint,
        } = elaborated;
        let checked = Checked {
            admissions: admissions.own,
            both: Rc::new(Correspondence::new(&current.snapshot)),
        };
        self.pool
            .free_later((current.snapshot, current.observations, current.holds_in));
        // Past here the theorem counts as elaborated on this thread.
        if !holds || !same_scope || !fln_elab::deprecations::republish(&deprecations) {
            return None;
        }
        if let Some(sink) = &scope.simp_arg_lint {
            sink.record_all(&lint);
        }
        CHECKED.set(vec![checked]);
        USED.fetch_add(1, Ordering::Relaxed);
        Some(Ready {
            elaborated: candidate.elaborated,
            uses_sorry,
        })
    }
}

impl Drop for LookAhead {
    fn drop(&mut self) {
        CHECKED.take();
    }
}

/// A character of a name's component, as names are usually written.
fn in_word(c: char) -> bool {
    c.is_alphanumeric() || matches!(c, '_' | '\'' | '!' | '?')
}

/// The last component of the declared name if `source` is a theorem without attributes, as far as
/// its first tokens tell. `None` also for a name that is not made of plain words.
fn theorem_name(source: &str) -> Option<&str> {
    use fln_parse::command_scope::after_trivia;
    let mut rest = after_trivia(source)?;
    loop {
        let end = rest
            .find(|c: char| !c.is_ascii_alphanumeric())
            .unwrap_or(rest.len());
        let word = &rest[..end];
        rest = after_trivia(&rest[end..])?;
        match word {
            "theorem" => break,
            "private" | "protected" => {}
            _ => return None,
        }
    }
    let end = rest
        .find(|c: char| !in_word(c) && c != '.')
        .unwrap_or(rest.len());
    // `foo.{u}` has its universe names after the dot.
    let name = rest[..end].strip_suffix('.').unwrap_or(&rest[..end]);
    let last = name.rsplit('.').next()?;
    let is_plain = last
        .chars()
        .next()
        .is_some_and(|c| c == '_' || c.is_alphabetic());
    (is_plain && !rest[end..].starts_with('«')).then_some(last)
}

/// The words of a command's text, in names, keywords and comments alike. Which declaration a name
/// means is only known once it is elaborated, but a use of `a.b.c` has the word `c` in it.
fn words(source: &str) -> impl Iterator<Item = &str> {
    source
        .split(|c: char| !in_word(c))
        .filter(|word| !word.is_empty())
}

/// The last component of a theorem's name.
fn declared(syntax: &Syntax) -> Option<String> {
    let Syntax::Node { args, .. } = syntax else {
        return None;
    };
    let Syntax::Node { args, .. } = args.get(1)? else {
        return None;
    };
    let Syntax::Node { args, .. } = args.get(1)? else {
        return None;
    };
    let Syntax::Ident { val, .. } = args.first()? else {
        return None;
    };
    match val.erase_macro_scopes().leaf_view() {
        LeafView::Str(component) => Some(component.to_owned()),
        LeafView::Num(_) | LeafView::Anonymous => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_theorem_is_recognised_by_its_first_tokens() {
        for (theorem, name) in [
            ("theorem a : True := trivial", "a"),
            ("  -- note\n  theorem a : True := trivial", "a"),
            (
                "/-- doc /- nested -/ -/\nprotected theorem x.a₁' : True := trivial",
                "a₁'",
            ),
            ("private theorem /- here -/ a : True := trivial", "a"),
            ("theorem a.{u} (α : Sort u) : True := trivial", "a"),
            ("theorem x.b(h : True) : True := h", "b"),
        ] {
            assert_eq!(theorem_name(theorem), Some(name), "{theorem}");
            let parsed = fln_parse::parse_source_command(theorem.as_bytes()).expect(theorem);
            assert_eq!(declared(parsed.syntax()).as_deref(), Some(name));
        }
        for other in [
            "",
            "def a := 1",
            "@[simp] theorem a : True := trivial",
            "theorems",
            "/- open",
            "-- theorem",
            "private def a := 1",
            "example : True := trivial",
            "theorem «a» : True := trivial",
            "theorem x.«a b» : True := trivial",
            "theorem : True := trivial",
        ] {
            assert_eq!(theorem_name(other), None, "{other}");
        }
    }

    /// The draft waits for the statement of the next theorem, and has no use yet for one that is
    /// further on.
    #[test]
    fn workers_do_first_what_the_draft_needs_first() {
        struct Note(usize, Arc<Mutex<Vec<usize>>>);
        impl Run for Note {
            fn run(&self) {
                lock(&self.1).push(self.0);
            }
        }
        let done = Arc::<Mutex<Vec<usize>>>::default();
        let note = |number| Arc::new(Note(number, Arc::clone(&done)));
        // Without a thread everything stays in the queue.
        let mut pool = Pool::new(0);
        pool.submit(note(100));
        for command in [7, 5, 9] {
            pool.submit_needed(command, note(command));
        }
        pool.submit(note(101));
        pool.submit_needed(6, note(6));
        // The draft has another idea of the command now.
        pool.submit_needed(9, note(90));
        while let Some(job) = lock(&pool.shared.queue).next() {
            job.run();
        }
        assert_eq!(*lock(&done), [5, 6, 7, 90, 100, 101]);
    }

    #[test]
    fn a_file_gets_more_threads_only_when_the_loop_asks_for_what_nobody_was_free_to_do() {
        /// Not done before the gate is open.
        struct Closed(Arc<(Mutex<bool>, Condvar)>);
        impl Run for Closed {
            fn run(&self) {
                let mut open = lock(&self.0.0);
                while !*open {
                    open = self.0.1.wait(open).unwrap();
                }
            }
        }
        /// Opens it at the end, or else a pool would wait for its workers when this test fails.
        struct Opening(Arc<(Mutex<bool>, Condvar)>);
        impl Drop for Opening {
            fn drop(&mut self) {
                *lock(&self.0.0) = true;
                self.0.1.notify_all();
            }
        }
        let gate = Arc::new((Mutex::new(false), Condvar::new()));
        let mut pool = Pool::new(40);
        let opening = Opening(Arc::clone(&gate));
        for _ in 0..60 {
            pool.submit(Arc::new(Closed(Arc::clone(&gate))));
        }
        assert_eq!(pool.threads.len(), AT_FIRST);

        // Done, and at once with a worker, who is still at it.
        pool.needs(&Task::<(), ()>::finished(()));
        let begun = |queued| {
            let task = Task::<(), ()>::new(TaskState::Running);
            task.queued.set(queued).unwrap();
            task
        };
        pool.needs(&begun(PATIENCE));
        assert_eq!((pool.enough, pool.threads.len()), (AT_FIRST, AT_FIRST));

        // Not begun, and begun late.
        pool.needs(&Task::<(), ()>::of(Some(Box::new(()))));
        assert_eq!((pool.enough, pool.threads.len()), (17, 17));
        for most in [26, 39, 40, 40] {
            pool.needs(&begun(PATIENCE * 2));
            assert_eq!((pool.enough, pool.threads.len()), (most, most));
        }
        drop(opening);
        drop(pool);

        // Without work there is nothing for more threads to do, and never more than there may be.
        let mut pool = Pool::new(12);
        pool.needs(&begun(PATIENCE * 2));
        assert_eq!((pool.enough, pool.threads.len()), (12, 0));
        assert_eq!(Pool::new(4).enough, 4);
    }

    #[test]
    fn every_use_of_a_name_has_its_last_component_among_the_words() {
        let source = "theorem t : ∀x, p.a x → q := fun x h => ⟨x.b h, ←c₁, @d! _, (·.e')⟩";
        let words: Vec<_> = words(source).collect();
        for name in ["a", "b", "c₁", "d!", "e'", "q"] {
            assert!(words.contains(&name), "{name} in {words:?}");
        }
    }

    #[test]
    fn another_job_is_started_only_if_it_gets_further() {
        let job = |last_scope, taken: Option<u64>, unfinished| {
            let job = Job {
                last_scope,
                unfinished: AtomicBool::new(unfinished),
                ..Job::of(None)
            };
            if let Some(taken) = taken {
                job.taken.set(taken).unwrap();
            }
            job
        };
        // Not read yet, or not a theorem that can be read.
        assert!(!job(None, None, false).is_worth_another(Some(1), true));
        // Read while it had to wait.
        assert!(!job(None, Some(0), true).is_worth_another(Some(1), false));
        assert!(job(None, Some(0), true).is_worth_another(None, true));
        // Read without knowing its numbers.
        assert!(!job(None, Some(2), true).is_worth_another(None, true));
        assert!(job(None, Some(2), true).is_worth_another(Some(1), true));
        // Elaborated, with the right numbers and with others.
        assert!(!job(Some(1), Some(2), false).is_worth_another(Some(1), true));
        assert!(job(Some(1), Some(2), false).is_worth_another(Some(3), true));
        assert!(!job(Some(1), Some(0), false).is_worth_another(Some(3), true));
    }

    #[test]
    fn a_settled_job_is_never_worth_another() {
        for finished in [false, true] {
            for unfinished in [false, true] {
                for taken in [None, Some(0), Some(2)] {
                    let job = Job {
                        last_scope: Some(1),
                        unfinished: AtomicBool::new(unfinished),
                        finished: AtomicBool::new(finished),
                        ..Job::of(None)
                    };
                    if let Some(taken) = taken {
                        job.taken.set(taken).unwrap();
                    }
                    let mut positions = [None, Some(1), Some(3)]
                        .into_iter()
                        .flat_map(|last| [(last, false), (last, true)]);
                    let ever = positions.any(|(last, free)| job.is_worth_another(last, free));
                    assert!(!(job.is_settled() && ever));
                    // It is only said of a job that is done, which can still change until then.
                    let done_for_good = finished && !unfinished && taken != Some(2);
                    assert_eq!(job.is_settled(), done_for_good);
                }
            }
        }
    }

    #[test]
    fn a_task_is_run_once_or_taken_back() {
        let task = || Task::<u8, u8>::of(Some(Box::new(3)));
        let run = |task: &Task<u8, u8>| {
            let mut seen = Vec::new();
            task.run(
                |work| Some(Box::new(work + 1)),
                |result| seen.push(result.copied()),
            );
            seen
        };
        let done = task();
        assert_eq!(run(&done), [Some(4)]);
        assert_eq!(run(&done), []);
        assert_eq!(done.finish(), Some(Box::new(4)));
        assert_eq!(done.finish(), None);
        let done = Task::<u8, u8>::finished(5);
        assert_eq!(run(&done), []);
        assert_eq!(done.finish(), Some(Box::new(5)));
        // Finished without a result, and finished for good.
        let done = Task::<u8, u8>::of(None);
        assert_eq!(done.finish(), None);
        done.withdraw();
        assert_eq!(run(&done), []);
        assert!(matches!(&*lock(&done.state), TaskState::Done(None)));
        // Given up, and taken back by the loop.
        let waiting = task();
        waiting.withdraw();
        assert_eq!(run(&waiting), []);
        let waiting = task();
        assert_eq!(waiting.finish(), None);
        assert_eq!(run(&waiting), []);
        // A panic is no result.
        let mut seen = None;
        let panics = task();
        panics.run(
            |_| panic!("in a worker"),
            |result| seen = Some(result.copied()),
        );
        assert_eq!((seen, panics.finish()), (Some(None), None));
        // The loop waits for a running task, however late it ends.
        let running = Arc::new(task());
        let (begun, has_begun) = std::sync::mpsc::channel();
        let worker = {
            let running = Arc::clone(&running);
            std::thread::spawn(move || {
                let slowly = |work: u8| {
                    begun.send(()).unwrap();
                    std::thread::sleep(std::time::Duration::from_millis(20));
                    Some(Box::new(work))
                };
                running.run(slowly, |_| ());
            })
        };
        has_begun.recv().unwrap();
        assert_eq!(running.finish(), Some(Box::new(3)));
        worker.join().unwrap();
    }
}
