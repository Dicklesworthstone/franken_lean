//! A draft of a `module` file, which runs ahead of the command loop that checks it.
//!
//! In such a file most theorems have attributes, other commands stand between them, and each is
//! elaborated in two worlds. So the loop cannot tell from the text what comes next, as it can for a
//! plain run of theorems. Instead the same loop runs a second time on a thread of its own, the
//! *draft*, with the same commands from the same start. It never does a theorem's proof: it
//! elaborates the statement, hands the whole theorem to a worker, and goes on with a stand-in for
//! it ([`fln_env::environment::draft`]). It needs the value of a definition, so it elaborates that
//! itself, but leaves it to a worker to have it checked. Much of this has been done by the time that
//! it gets there ([`ahead`]). What it reports and declares is thrown away.
//!
//! The loop that counts, the *publisher*, asks for each declaration that it is about to elaborate
//! whether somebody has done that ([`known`]). It takes the result only if the work would have come
//! out the same where it is itself: the command is the same, the scopes are, and what was read of
//! the draft's environments for it reads the same in the publisher's
//! ([`Correspondence::answers`]). The admissions of the declarations are held to the same rule by
//! [`fln_admission::snapshot`]. Otherwise it does the work itself, as if there were no draft. So
//! neither the draft nor the timing can change a result or a message (FL-INV-01). A draft that has
//! gone astray only costs time.
mod ahead;

use self::ahead::{Ahead, Outline};
use super::{
    Admissions, CHECKED, Candidate, Checked, Declarations, Elaborated, Place, Pool, Position, Run,
    Task, USED, WORKER_STACK_BYTES, lock,
};
use crate::Engine;
use fln_admission::EngineAdmissionLimits;
use fln_core::name::Name;
use fln_core::options::KVMap;
use fln_core::outcome::Inconclusive;
use fln_elab::source::scope::SourceScope;
use fln_elab::source::{ElaboratedDeclaration, TheoremStatement};
use fln_env::environment::draft::{Correspondence, stand_in};
use fln_env::extensions::ExtensionEntry;
use fln_env::observation::Observations;
use fln_kernel::Declaration;
use fln_parse::BytePos;
use fln_parse::extensions::FileHistory;
use fln_syntax::tree::Syntax;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, Mutex, PoisonError};

/// A file with fewer theorems is done before a draft of it would be of use.
const FEWEST_THEOREMS: usize = 4;

/// Whether a draft of these commands is worth its thread.
pub(crate) fn is_worthwhile<'s>(commands: impl Iterator<Item = &'s [u8]>) -> bool {
    commands
        .filter(|command| {
            std::str::from_utf8(command)
                .is_ok_and(|source| super::words(source).any(|word| word == "theorem"))
        })
        .nth(FEWEST_THEOREMS - 1)
        .is_some()
}

/// Where the command loop is about to elaborate a declaration.
pub(crate) struct Here<'a> {
    pub(crate) engine: &'a Engine,
    pub(crate) scope: &'a SourceScope,
    /// Where the statement is elaborated, if that is another place ([`Place::public`]).
    pub(crate) public: Option<(&'a Engine, &'a SourceScope)>,
    /// Whether importers only see the type of what is defined here.
    pub(crate) hides_body: bool,
    pub(crate) options: &'a KVMap,
    pub(crate) limits: EngineAdmissionLimits,
    /// Whether the loop recovers from an error in the proof.
    pub(crate) recovery: bool,
}

impl Here<'_> {
    /// What the theorem `syntax` states.
    fn state(&self, syntax: &Syntax) -> Option<TheoremStatement> {
        let private = (self.engine.environment(), self.scope);
        let public = self.public;
        let public = public.map(|(engine, scope)| (engine.environment(), scope));
        super::state(syntax, private, public, self.limits.kernel)
    }
}

/// What was read of the world of a [`Place`], and of its public one.
type Seen = (Arc<Observations>, Option<Arc<Observations>>);

/// What came of a declaration, and what was read for it.
struct Found {
    elaborated: Elaborated,
    admissions: Admissions,
    seen: Seen,
}

impl Place {
    fn at(here: &Here<'_>) -> Self {
        Self {
            engine: here.engine.clone(),
            scope: Arc::new(here.scope.clone()),
            public: here
                .public
                .map(|(engine, scope)| (engine.clone(), Arc::new(scope.clone()))),
            hides_body: here.hides_body,
            options: here.options.clone(),
            limits: here.limits,
            recovery: here.recovery,
        }
    }

    /// Whether the loop is about to do the same `here`, but for what the environments say.
    fn is_like(&self, here: &Here<'_>) -> bool {
        self.recovery == here.recovery
            && self.hides_body == here.hides_body
            && self.limits == here.limits
            && same_scope(&self.scope, here.scope)
            && match (&self.public, &here.public) {
                (None, None) => true,
                (Some((_, scope)), Some((_, now))) => same_scope(scope, now),
                _ => false,
            }
    }

    /// What the theorem `syntax` states, and what was read for that.
    fn state(&self, syntax: &Syntax) -> Option<(TheoremStatement, Seen)> {
        let (environment, observations) = self.engine.environment.observed();
        let public = self.public.as_ref();
        let (world, public) = public
            .map(|(engine, _)| engine.environment.observed())
            .unzip();
        let worlds = self.worlds(environment, world)?;
        let (engine, scope) = &worlds.private;
        let importers = worlds.public.as_ref();
        let importers = importers.map(|(engine, scope)| (engine.environment(), scope));
        let private = (engine.environment(), scope);
        let statement = super::state(syntax, private, importers, self.limits.kernel)?;
        (!worlds.asks_for_a_run()).then_some((statement, (observations, public)))
    }

    /// Elaborate `syntax`, and keep a record of what that reads. Nothing is checked yet.
    fn find(&self, syntax: &Syntax) -> Option<Found> {
        let (environment, observations) = self.engine.environment.observed();
        let public = self.public.as_ref();
        let (world, public) = public
            .map(|(engine, _)| engine.environment.observed())
            .unzip();
        Some(Found {
            elaborated: self.elaborate(syntax, environment, world)?,
            admissions: Admissions::default(),
            seen: (observations, public),
        })
    }
}

/// A declaration as the draft came to it.
struct Job {
    /// To elaborate it and have it checked. If the draft has elaborated it, that is finished, and
    /// only the other task is left.
    whole: Task<(), Found>,
    check: Task<Declarations, Admissions>,
    syntax: Syntax,
    place: Place,
}

impl Job {
    fn make(&self) -> Option<Box<Found>> {
        let mut found = self.place.find(&self.syntax)?;
        let declarations = self.place.declarations(&found.elaborated.candidate);
        found.admissions = self.place.check(declarations);
        Some(Box::new(found))
    }

    fn withdraw(&self) {
        self.whole.withdraw();
        self.check.withdraw();
    }
}

/// Whether an elaboration gives the same in both scopes, as far as that depends on them. What they
/// say about computability comes from the environments.
fn same_scope(scope: &SourceScope, now: &SourceScope) -> bool {
    scope.eq_but_for_computability(now)
        && scope.source_site == now.source_site
        && scope.simp_arg_lint.is_some() == now.simp_arg_lint.is_some()
}

impl Run for Job {
    fn run(&self) {
        self.whole.run(|()| self.make(), |_| ());
        self.check.run(
            |declarations| Some(Box::new(self.place.check(declarations))),
            |_| (),
        );
    }
}

/// The declarations of the commands that the publisher has not come to yet.
#[derive(Default)]
struct Jobs {
    of_command: BTreeMap<usize, Vec<Arc<Job>>>,
    /// The first command whose declarations the publisher can still ask for.
    from: usize,
    /// The command that the draft is at, while it can still offer a declaration of it.
    draft: Option<usize>,
}

/// What the draft and the publisher share.
struct Board {
    pool: Mutex<Pool>,
    jobs: Mutex<Jobs>,
    /// The draft has offered something, or is no longer where it was.
    progress: Condvar,
    /// Whether nobody has any more use for the draft.
    is_over: AtomicBool,
}

impl Board {
    /// Give `job` to a worker, unless the publisher is past its command.
    fn offer(&self, command: usize, job: &Arc<Job>) -> bool {
        {
            let mut jobs = lock(&self.jobs);
            if self.is_over.load(Ordering::Relaxed) || command < jobs.from {
                return false;
            }
            jobs.of_command
                .entry(command)
                .or_default()
                .push(Arc::clone(job));
        }
        self.progress.notify_all();
        lock(&self.pool).submit(job.clone());
        true
    }

    /// The draft is at `command` now, or at none for which it will offer anything.
    fn draft_is_at(&self, command: Option<usize>) {
        lock(&self.jobs).draft = command;
        self.progress.notify_all();
    }

    /// The declaration `syntax` of `command`. If there is none, there will not be one. A draft that
    /// is at this command is waited for: it is doing what the publisher would have to do.
    fn take(&self, command: usize, syntax: &Syntax) -> Option<Arc<Job>> {
        let mut jobs = lock(&self.jobs);
        loop {
            if let Some(offered) = jobs.of_command.get_mut(&command)
                && let Some(at) = offered.iter().position(|job| job.syntax == *syntax)
            {
                return Some(offered.swap_remove(at));
            }
            if jobs.draft != Some(command) {
                jobs.from = command + 1;
                return None;
            }
            jobs = self
                .progress
                .wait(jobs)
                .unwrap_or_else(PoisonError::into_inner);
        }
    }

    /// The publisher has come to `command`, and no longer needs what is before it.
    fn reach(&self, command: usize) {
        let passed = {
            let mut jobs = lock(&self.jobs);
            jobs.from = jobs.from.max(command);
            let rest = jobs.of_command.split_off(&command);
            std::mem::replace(&mut jobs.of_command, rest)
        };
        if !passed.is_empty() {
            for job in passed.values().flatten() {
                job.withdraw();
            }
            lock(&self.pool).free_later(passed);
        }
    }

    /// Nothing that the draft has done or will do is of use any more.
    fn end(&self) {
        self.is_over.store(true, Ordering::Relaxed);
        self.reach(usize::MAX);
    }
}

enum Role {
    Draft(Ahead),
    Publisher {
        /// The draft's environment and the publisher's.
        private: Rc<Correspondence>,
        /// The same for the world that importers see.
        public: Rc<Correspondence>,
    },
}

struct Part {
    board: Arc<Board>,
    /// The command that this loop is at.
    command: usize,
    role: Role,
}

thread_local! {
    /// The part that the command loop on this thread has.
    static PART: RefCell<Option<Part>> = const { RefCell::new(None) };
}

/// A part, for as long as this lives.
struct Playing {
    board: Arc<Board>,
    before: Option<Part>,
    is_publisher: bool,
}

impl Playing {
    fn start(board: &Arc<Board>, role: Role) -> Self {
        let is_publisher = matches!(role, Role::Publisher { .. });
        let part = Part {
            board: Arc::clone(board),
            command: 0,
            role,
        };
        Self {
            board: Arc::clone(board),
            before: PART.replace(Some(part)),
            is_publisher,
        }
    }
}

impl Drop for Playing {
    fn drop(&mut self) {
        CHECKED.take();
        PART.set(self.before.take());
        // Also if this loop panics: the draft's thread is waited for, and the publisher may be
        // waiting for the draft.
        if self.is_publisher {
            self.board.end();
        } else {
            self.board.draft_is_at(None);
        }
    }
}

/// The declaration that a row of `journal` is about.
fn subject(journal: &Name, row: &ExtensionEntry) -> Option<Name> {
    let known = [
        fln_elab::reducibility::row_subject,
        fln_elab::source::matcher::journal::row_subject,
        fln_elab::protected_names::row_subject,
        fln_elab::deprecations::row_subject,
        fln_elab::eliminator_tags::row_subject,
        fln_elab::noncomputable::row_subject,
        fln_elab::macro_inline::row_subject,
    ];
    known.iter().find_map(|subject| subject(journal, row))
}

/// `publish`, with `draft` running ahead of it on a thread of its own. Both run the command loop on
/// the same commands, from the same `engine` and `public` engine.
pub(crate) fn beside<R>(
    workers: usize,
    (engine, public): (&Engine, &Engine),
    draft: impl FnOnce() + Send,
    publish: impl FnOnce() -> R,
) -> R {
    let board = Arc::new(Board {
        pool: Mutex::new(Pool::new(workers)),
        jobs: Mutex::default(),
        progress: Condvar::new(),
        is_over: AtomicBool::new(false),
    });
    let role = Role::Publisher {
        private: Rc::new(Correspondence::with_subjects(engine.environment(), subject)),
        public: Rc::new(Correspondence::with_subjects(public.environment(), subject)),
    };
    let tables = fln_elab::warm::Tables::of_this_thread();
    let history = FileHistory::of_this_thread();
    std::thread::scope(|threads| {
        let ahead = std::thread::Builder::new()
            .name("fln-draft".to_owned())
            .stack_size(WORKER_STACK_BYTES)
            .spawn_scoped(threads, {
                let board = Arc::clone(&board);
                move || {
                    tables.install();
                    let _playing = Playing::start(&board, Role::Draft(Ahead::default()));
                    history.enter(draft);
                }
            });
        // Without that thread the publisher finds nothing done.
        let playing = Playing::start(&board, role);
        let result = publish();
        drop(playing);
        if let Ok(ahead) = ahead {
            // A draft that panics has only ended early.
            let _ = ahead.join();
        }
        result
    })
}

/// Whether the command loop on this thread is only a draft.
pub(crate) fn is_draft() -> bool {
    PART.with_borrow(|part| {
        part.as_ref()
            .is_some_and(|part| matches!(part.role, Role::Draft(_)))
    })
}

/// The loop is about to go on with a step of `command`. Why it should not, if it is a draft that
/// nobody needs any more.
pub(crate) fn begin(command: usize) -> Option<Inconclusive> {
    PART.with_borrow_mut(|part| {
        let part = part.as_mut()?;
        match part.role {
            Role::Draft(_) => {
                part.command = command;
                part.board.draft_is_at(Some(command));
                part.board
                    .is_over
                    .load(Ordering::Relaxed)
                    .then(finished_draft)
            }
            Role::Publisher { .. } => {
                if part.command < command {
                    part.board.reach(command);
                }
                part.command = command;
                None
            }
        }
    })
}

/// The loop is about to start on the command `index` of the file, the first of `commands`, which
/// goes on with those after it. `public` is the world that importers see. A draft gives the workers
/// what it is going to need.
pub(crate) fn foresee<'s>(
    index: usize,
    commands: impl Iterator<Item = (usize, BytePos, &'s [u8])>,
    at: &Position<'_>,
    public: &Engine,
) {
    PART.with_borrow_mut(|part| {
        if let Some(Part { board, role, .. }) = part
            && let Role::Draft(ahead) = role
        {
            ahead.extend(board, index, commands, at, public);
        }
    });
}

/// The loop is through with the commands. Why it should stop there, if it is a draft: the linters
/// come next.
pub(crate) fn end() -> Option<Inconclusive> {
    is_draft().then(finished_draft)
}

fn finished_draft() -> Inconclusive {
    Inconclusive::cancelled("the draft of a source file")
}

/// The declaration `syntax`, which the loop is about to elaborate `here`, if it does not have to.
/// For the publisher that is what somebody made of it before. What the elaboration reported besides
/// has then been reported on this thread, and the next admissions know what both seats have
/// accepted. For a draft it is a theorem without its proof, or a definition that nobody has checked.
pub(crate) fn known(syntax: &Syntax, here: &Here<'_>) -> Option<Candidate> {
    // Out of its place meanwhile: nothing below asks for it.
    let mut part = PART.take()?;
    let known = if fln_elab::source::trace::may_emit_trace(syntax, &here.scope.options) {
        None
    } else {
        match &mut part.role {
            Role::Draft(ahead) if fln_elab::source::is_theorem(syntax) => {
                outline(&part.board, part.command, ahead, syntax, here)
            }
            Role::Draft(ahead) => define(&part.board, part.command, ahead, syntax, here),
            Role::Publisher { private, public } => {
                take(&part.board, part.command, (private, public), syntax, here)
            }
        }
    };
    PART.set(Some(part));
    known
}

/// A definition or an instance, which a worker gets to have checked.
fn define(
    board: &Board,
    command: usize,
    ahead: &mut Ahead,
    syntax: &Syntax,
    here: &Here<'_>,
) -> Option<Candidate> {
    let place = Place::at(here);
    let known = ahead.take(board, syntax, here);
    let (candidate, whole, check) = if let Some((Outline::Definition(found), false)) = known {
        // It will do for a draft. The publisher gets one that was elaborated where it is itself.
        let candidate = found.elaborated.candidate;
        (candidate, Task::of(Some(Box::new(()))), Task::of(None))
    } else {
        let known = known.and_then(|(outline, _)| match outline {
            Outline::Definition(found) => Some(*found),
            Outline::Theorem(_) => None,
        });
        let Some(found) = known.or_else(|| place.find(syntax)) else {
            // The publisher will see for itself what is wrong with it.
            board.draft_is_at(None);
            return None;
        };
        let candidate = found.elaborated.candidate.clone();
        let declarations = place.declarations(&candidate);
        let check = Task::of(Some(Box::new(declarations)));
        (candidate, Task::finished(found), check)
    };
    let job = Arc::new(Job {
        whole,
        check,
        syntax: syntax.clone(),
        place,
    });
    board.offer(command, &job);
    Some(candidate)
}

/// The theorem without its proof, which a worker gets to do.
fn outline(
    board: &Board,
    command: usize,
    ahead: &mut Ahead,
    syntax: &Syntax,
    here: &Here<'_>,
) -> Option<Candidate> {
    let job = Arc::new(Job {
        whole: Task::of(Some(Box::new(()))),
        check: Task::of(None),
        syntax: syntax.clone(),
        place: Place::at(here),
    });
    board.offer(command, &job);
    let statement = match ahead.take(board, syntax, here) {
        Some((Outline::Theorem(statement), _)) => Some(*statement),
        _ => here.state(syntax),
    };
    let Some(statement) = statement else {
        // It has a `match`, or it is wrong.
        job.run();
        let made = |found: Option<&Found>| found.map(|found| found.elaborated.candidate.clone());
        return job.whole.look(made);
    };
    Some(Candidate {
        proof_valued: true,
        hidden_body: true,
        elaborated: ElaboratedDeclaration {
            declaration: Declaration::Thm(stand_in(statement.base)),
            auxiliary_declarations: statement.auxiliary_declarations,
            auxiliary_visibility: statement.auxiliary_visibility,
            equation_info: None,
            matchers: Vec::new(),
            compiled_value: None,
            compiled_sunfold: None,
            local_functions: Vec::new(),
            local_function_reducibilities: Vec::new(),
            local_function_equations: Vec::new(),
            irreducible: false,
            noncomputable: false,
        },
    })
}

/// What somebody made of the declaration, if elaborating it `here` would give the same.
fn take(
    board: &Board,
    command: usize,
    (private, public): (&mut Rc<Correspondence>, &mut Rc<Correspondence>),
    syntax: &Syntax,
    here: &Here<'_>,
) -> Option<Candidate> {
    for checked in CHECKED.take() {
        lock(&board.pool).free_later(checked.admissions);
    }
    if board.is_over.load(Ordering::Relaxed) {
        return None;
    }
    let job = board.take(command, syntax)?;
    // Draft and publisher are both just before this declaration.
    let world = here.engine.environment();
    let advance = |both: &mut Rc<Correspondence>, draft: &Engine, now: &Engine| {
        Rc::get_mut(both).is_some_and(|both| both.advance(draft.environment(), now.environment()))
    };
    let follows = advance(private, &job.place.engine, here.engine)
        && match (&job.place.public, &here.public) {
            (Some((draft, _)), Some((now, _))) => advance(public, draft, now),
            _ => true,
        }
        // Nobody records that they looked for a constant of such a name.
        && !private
            .only_real()
            .any(fln_elab::eliminator_tags::is_smart_unfolding);
    if !follows {
        board.end();
        return None;
    }
    if !job.place.is_like(here) {
        job.withdraw();
        return None;
    }
    lock(&board.pool).needs(&job.whole);
    let found = job.whole.finish();
    let Found {
        elaborated,
        admissions,
        seen: (observations, public_observations),
    } = *found?;
    let holds = private.answers(private.draft(), world, &observations)
        && match (&public_observations, &here.public) {
            (Some(observations), Some((now, _))) => {
                public.answers(public.draft(), now.environment(), observations)
            }
            (None, None) => true,
            _ => false,
        };
    let admissions = match holds.then(|| job.check.finish()).flatten() {
        Some(checked) => *checked,
        None => admissions,
    };
    let Elaborated {
        candidate,
        deprecations,
        lint,
        ..
    } = elaborated;
    job.withdraw();
    lock(&board.pool).free_later((job, observations, public_observations));
    // Past here the declaration counts as elaborated on this thread.
    if !holds || !fln_elab::deprecations::republish(&deprecations) {
        return None;
    }
    if let Some(sink) = &here.scope.simp_arg_lint {
        sink.record_all(&lint);
    }
    let checked = |admissions, both: &Rc<Correspondence>| Checked {
        admissions,
        both: Rc::clone(both),
    };
    CHECKED.set(vec![
        checked(admissions.own, private),
        checked(admissions.exposed, public),
    ]);
    USED.fetch_add(1, Ordering::Relaxed);
    Some(candidate)
}
