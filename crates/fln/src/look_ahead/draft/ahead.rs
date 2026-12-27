//! What comes next in a draft.
//!
//! The draft of a file ([`super`]) has to elaborate the statement of every theorem and the whole of
//! every definition, since any later command may need them, and everybody else waits for it. So
//! workers go ahead of the draft in turn: they read the next declarations and elaborate that much
//! of them in the environments that the draft has now. When the draft comes to one of them it takes
//! the result, unless it has reason to expect another one: the syntax or the scopes are not the
//! same, a name that was looked for in vain has been declared since, or a definition could share a
//! matcher that has. Attributes that were added since can make a difference too, but seldom do. If
//! one does, the draft is wrong from there on, and the publisher finds what depends on it to be of
//! no use, as it compares everything.
//!
//! Which earlier declarations a later one needs is guessed from the words of its text. A command
//! that moves the scope is followed in advance ([`Stretch`]), and an attribute is taken to be of no
//! concern to the statements after it. Any other command can change how the ones after it are read,
//! so nothing beyond it is begun before the draft has passed it. A wrong guess only costs time.
use super::{Board, Found, Here, Place, Seen, subject};
use crate::Engine;
use crate::look_ahead::{PER_WORKER, Position, Run, Task, in_word, lock, words};
use crate::source_check::grammar::{SourceGrammar, resolver};
use crate::source_check::scopes::Scopes;
use crate::source_records::{ScopedCommandSyntax, parse_scoped_command};
use fln_admission::EngineAdmissionLimits;
use fln_core::name::Name;
use fln_core::options::KVMap;
use fln_elab::source::scope::SourceScope;
use fln_elab::source::scope::simp::lint::SimpArgLintSink;
use fln_elab::source::{self as elab, TheoremStatement};
use fln_env::environment::draft::Correspondence;
use fln_parse::BytePos;
use fln_parse::command_scope::{ScopeCommand, after_trivia};
use fln_parse::extensions::{ActiveGrammar, FileScopes, is_active_command_macro};
use fln_syntax::tree::Syntax;
use std::cell::RefCell;
use std::collections::{HashMap, VecDeque};
use std::rc::Rc;
use std::sync::Arc;

/// How far the workers go ahead of the draft at most. By then much has been declared that they do
/// not know of.
const FURTHEST: usize = 64;

/// As much of a declaration as the draft needs.
pub(super) enum Outline {
    Theorem(Box<TheoremStatement>),
    Definition(Box<Found>),
}

/// What a worker made of a declaration, and what it read for that.
struct Sighted {
    syntax: Syntax,
    place: Place,
    outline: Outline,
    seen: Seen,
}

/// A command that a worker is to look at.
struct Work {
    source: Arc<[u8]>,
    offset: BytePos,
    grammar: Arc<ActiveGrammar>,
    /// The last macro scope taken when the draft handed this out.
    last_scope: u64,
    scopes: Arc<Scopes>,
    engine: Engine,
    public: Engine,
    options: KVMap,
    limits: EngineAdmissionLimits,
    recovery: bool,
}

impl Work {
    /// The declaration as the loop is going to elaborate it, and where. `None` if it is another
    /// command than it seemed, or if there is an error in it.
    fn read(&self) -> Option<(Syntax, Place)> {
        if !matches!(fln_parse::command_scope::parse(&self.source), Ok(None)) {
            return None;
        }
        let environment = self.engine.environment();
        let lint = |scope: &SourceScope| {
            (environment.contains(&Name::from_components(["sorryAx"]))
                && crate::unused_variables::linter_value(
                    &scope.options,
                    &["linter", "unusedSimpArgs"],
                ))
            .then(SimpArgLintSink::new)
        };
        let here = |mut scope: SourceScope, lint: &Option<SimpArgLintSink>| {
            let site = scope.source_site.as_ref();
            scope.source_site = site.map(|site| site.at_offset(self.offset));
            scope.simp_arg_lint.clone_from(lint);
            Arc::new(scope)
        };
        // The first words tell how the rest is read, and what was read tells whether that was right.
        let is_exported = {
            let prefix = self.scopes.current.for_command_prefix(&self.source).ok()?;
            prefix.exports_declaration()
        };
        let place = |scope: SourceScope| {
            let lint = lint(&scope);
            let place = Place {
                engine: self.engine.clone(),
                scope: here(scope, &lint),
                public: None,
                hides_body: false,
                options: self.options.clone(),
                limits: self.limits,
                recovery: self.recovery,
            };
            (place, lint)
        };
        let (syntax, place) = if is_exported {
            let ScopedCommandSyntax::Definition(parsed) =
                parse_scoped_command(&self.source).ok()?
            else {
                return None;
            };
            let syntax = parsed.syntax().clone();
            let scope = self.scopes.declaration_scope(&syntax).ok()?;
            if !scope.exports_declaration() {
                return None;
            }
            let shown = scope.expose_definitions;
            let (mut place, lint) = place(scope);
            let of_importers =
                std::mem::replace(&mut place.scope, here(self.scopes.current.clone(), &lint));
            place.public = Some((self.public.clone(), of_importers));
            place.hides_body = elab::is_definition_body(&syntax) && !shown;
            place.recovery = false;
            (syntax, place)
        } else {
            let parsed = fln_parse::parse_source_command(&self.source).ok()?;
            if is_active_command_macro(parsed.syntax()) {
                return None;
            }
            let scope = self.scopes.declaration_scope(parsed.syntax()).ok()?;
            if scope.exports_declaration() {
                return None;
            }
            let names = resolver(environment, &scope);
            let parsed = SourceGrammar::expand_command(parsed, names).ok()?;
            (parsed.into_syntax(), place(scope).0)
        };
        let is_declaration = elab::is_theorem(&syntax)
            || elab::is_instance(&syntax)
            || elab::is_definition_body(&syntax) && !elab::partial::is_partial(&syntax);
        is_declaration.then_some((syntax, place))
    }

    fn run(&self) -> Option<Box<Sighted>> {
        let (read, _) = self.grammar.rehearse(self.last_scope, || self.read());
        let (syntax, place) = read?;
        let (outline, seen) = if elab::is_theorem(&syntax) {
            let (statement, seen) = place.state(&syntax)?;
            (Outline::Theorem(Box::new(statement)), seen)
        } else {
            let found = place.find(&syntax)?;
            let seen = found.seen.clone();
            (Outline::Definition(Box::new(found)), seen)
        };
        Some(Box::new(Sighted {
            syntax,
            place,
            outline,
            seen,
        }))
    }
}

impl Run for Task<Work, Sighted> {
    fn run(&self) {
        Task::run(self, |work| work.run(), |_| ());
    }
}

/// Where the draft was when it handed something out, and how the worlds that it has had since
/// compare with those.
struct Start {
    engine: Engine,
    public: Engine,
    both: RefCell<(Correspondence, Correspondence)>,
}

impl Start {
    fn new(engine: &Engine, public: &Engine) -> Self {
        let of = |engine: &Engine| Correspondence::with_subjects(engine.environment(), subject);
        Self {
            engine: engine.clone(),
            public: public.clone(),
            both: RefCell::new((of(engine), of(public))),
        }
    }

    /// Whether no name that was looked for in vain then is declared `here`.
    fn is_likely(&self, (read, public_read): &Seen, here: &Here<'_>) -> bool {
        let (private, public) = &mut *self.both.borrow_mut();
        let holds = |both: &mut Correspondence,
                     then: &Engine,
                     now: &Engine,
                     read: &fln_env::observation::Observations| {
            both.advance(then.environment(), now.environment())
                && !both.only_real().any(|name| read.was_absent(name))
        };
        holds(private, &self.engine, here.engine, read)
            && match (public_read, &here.public) {
                (Some(read), Some((now, _))) => holds(public, &self.public, now, read),
                (None, None) => true,
                _ => false,
            }
    }

    /// Whether everything that was read then reads the same `here`.
    fn answers(&self, (read, public_read): &Seen, here: &Here<'_>) -> bool {
        let (private, public) = &mut *self.both.borrow_mut();
        let holds = |both: &mut Correspondence, then: &Engine, now: &Engine, read| {
            let (then, now) = (then.environment(), now.environment());
            both.advance(then, now) && both.answers(then, now, read)
        };
        holds(private, &self.engine, here.engine, read)
            && match (public_read, &here.public) {
                (Some(read), Some((now, _))) => holds(public, &self.public, now, read),
                (None, None) => true,
                _ => false,
            }
            // Nobody records that they looked for a constant of such a name.
            && !private
                .only_real()
                .any(fln_elab::eliminator_tags::is_smart_unfolding)
    }
}

/// Where the commands between two that move the scope are.
struct Stretch {
    scopes: Arc<Scopes>,
    syntax: FileScopes,
    grammar: Arc<ActiveGrammar>,
}

impl Stretch {
    /// Where the draft is.
    fn here(at: &Position<'_>, grammar: &Arc<ActiveGrammar>) -> Self {
        Self {
            scopes: Arc::new(at.scopes.clone()),
            syntax: at.grammar.file().scopes_after(None, &[]),
            grammar: Arc::clone(grammar),
        }
    }

    /// Where `commands` lead to from here, as far as that can be told in the worlds that the draft
    /// has now. `None` if one of them does not do for the loop either, or not yet.
    fn after(
        &self,
        commands: Vec<ScopeCommand>,
        at: &Position<'_>,
        public: &Engine,
    ) -> Option<Rc<Self>> {
        let file = at.grammar.file();
        let syntax = file.scopes_after(Some(&self.syntax), &commands);
        let mut scopes = Scopes::clone(&self.scopes);
        for command in commands {
            scopes.check_limits(&command).ok()?;
            let (private, public) = (at.engine.environment(), public.environment());
            scopes
                .transition_worlds(command, private, Some(public))
                .ok()?;
        }
        Some(Rc::new(Self {
            scopes: Arc::new(scopes),
            grammar: file.grammar_in(&syntax),
            syntax,
        }))
    }
}

/// Whether `control` does nothing but move the scope.
fn moves(control: &ScopeCommand) -> bool {
    matches!(
        control,
        ScopeCommand::Namespace(_)
            | ScopeCommand::Section(_)
            | ScopeCommand::SectionWithModifiers { .. }
            | ScopeCommand::End(_)
            | ScopeCommand::Open(_)
            | ScopeCommand::OpenExplicit { .. }
            | ScopeCommand::OpenHiding { .. }
            | ScopeCommand::OpenRenaming { .. }
            | ScopeCommand::OpenScoped(_)
            | ScopeCommand::SetOption { .. }
            | ScopeCommand::Universe(_)
            | ScopeCommand::Include(_)
            | ScopeCommand::Omit(_)
    )
}

/// What a command does, as far as whoever goes past it has to know.
enum Step<'s> {
    /// What its text says from this byte on, and where that is if it is not where the command is:
    /// an `open … in` can come before it.
    Declares(Head<'s>, usize, Option<Rc<Stretch>>),
    /// The commands after it are there.
    Moves(Rc<Stretch>),
}

impl<'s> Step<'s> {
    /// The step of the command `source` in `stretch`, which has at most `most` heads with an `in`.
    /// `None` for a command that has to be passed first.
    fn of(
        source: &'s [u8],
        stretch: &Stretch,
        at: &Position<'_>,
        public: &Engine,
        most: usize,
    ) -> Option<Self> {
        let text = std::str::from_utf8(source).ok()?;
        if let Some(head) = head(text) {
            return Some(Self::Declares(head, 0, None));
        }
        let parse = |source| {
            let last = at.grammar.last_macro_scope();
            let parse = || fln_parse::command_scope::parse(source);
            stretch.grammar.rehearse(last, parse).0.ok()?
        };
        let (first, body) = match parse(source)? {
            ScopeCommand::OpenIn {
                names,
                scoped: true,
                body,
            } => (ScopeCommand::OpenScoped(names), body),
            ScopeCommand::OpenIn { names, body, .. } => (ScopeCommand::Open(names), body),
            ScopeCommand::SetOptionIn { name, value, body } => {
                (ScopeCommand::SetOption { name, value }, body)
            }
            ScopeCommand::In { head, body } => (parse(source.get(..head)?)?, body),
            control if moves(&control) => {
                return Some(Self::Moves(stretch.after(vec![control], at, public)?));
            }
            _ => return None,
        };
        if most == 0 || !moves(&first) {
            return None;
        }
        let within = stretch.after(vec![ScopeCommand::Section(None), first], at, public)?;
        match Self::of(source.get(body..)?, &within, at, public, most - 1)? {
            Self::Declares(head, from, inner) => {
                Some(Self::Declares(head, body + from, inner.or(Some(within))))
            }
            Self::Moves(_) => None,
        }
    }
}

/// What the first words of a command say about it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Head<'s> {
    kind: Kind,
    /// The last component of the name that it declares, if that is made of plain words.
    name: Option<&'s str>,
}

impl Head<'static> {
    const NOTHING: Self = Self {
        kind: Kind::Nothing,
        name: None,
    };
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// Nothing that a statement after it is likely to need. As a rule there are only white space
    /// and comments, or it is an attribute.
    Nothing,
    Theorem,
    Definition,
    Instance,
    /// Something that the draft has to declare itself.
    Other,
}

/// `None` for any other command.
fn head(source: &str) -> Option<Head<'_>> {
    const NOTHING: Option<Head<'static>> = Some(Head::NOTHING);
    let mut rest = after_trivia(source)?;
    let kind = loop {
        if let Some(attributes) = rest.strip_prefix("@[") {
            // An attribute has brackets in it at most in pairs.
            let mut depth = 1usize;
            let end = attributes.find(|c| {
                match c {
                    '[' => depth += 1,
                    ']' => depth -= 1,
                    _ => {}
                }
                depth == 0
            })?;
            rest = after_trivia(&attributes[end + 1..])?;
            continue;
        }
        let end = rest
            .find(|c: char| !c.is_ascii_alphanumeric())
            .unwrap_or(rest.len());
        let word = &rest[..end];
        rest = after_trivia(&rest[end..])?;
        match word {
            "" if rest.is_empty() => return NOTHING,
            "theorem" => break Kind::Theorem,
            "def" | "abbrev" => break Kind::Definition,
            "instance" => break Kind::Instance,
            "class" if rest.starts_with("inductive") => {}
            "inductive" | "structure" | "class" | "axiom" | "opaque" => break Kind::Other,
            "example" | "export" => return NOTHING,
            "grind" if rest.starts_with("_pattern") => return NOTHING,
            // A local one holds for the scope, and so does one before an `in`.
            "attribute" if !words(rest).any(|word| matches!(word, "local" | "in")) => {
                return NOTHING;
            }
            "private" | "protected" | "public" | "noncomputable" | "unsafe" | "nonrec" => {}
            _ => return None,
        }
    };
    let end = rest
        .find(|c: char| !in_word(c) && c != '.')
        .unwrap_or(rest.len());
    let name = rest[..end].strip_suffix('.').unwrap_or(&rest[..end]);
    let last = name.rsplit('.').next().filter(|last| !last.is_empty());
    Some(Head {
        kind,
        name: last.filter(|_| !rest[end..].starts_with('«')),
    })
}

struct Entry {
    index: usize,
    /// Where the command is.
    stretch: Rc<Stretch>,
    /// Where what it declares is, if that is not the same.
    within: Option<Rc<Stretch>>,
    /// What it declares, and where that begins in the file.
    source: Arc<[u8]>,
    offset: BytePos,
    /// Whether there is anything to elaborate.
    is_declaration: bool,
    /// The last component of the name that it declares.
    declares: Option<String>,
    /// The last command before this one that it seems to need.
    waits_for: Option<usize>,
    begun: Option<Begun>,
}

/// What a worker has been given, and where that starts from.
struct Begun {
    task: Arc<Task<Work, Sighted>>,
    start: Rc<Start>,
}

impl Drop for Entry {
    fn drop(&mut self) {
        if let Some(begun) = &self.begun {
            begun.task.withdraw();
        }
    }
}

/// The commands from the one that the draft is at, up to one that has to be passed first.
#[derive(Default)]
pub(super) struct Ahead {
    run: VecDeque<Entry>,
    /// Where the command after them is.
    next: Option<Rc<Stretch>>,
    /// The command after them, if it has to be passed first.
    stop: Option<usize>,
    /// By the last component of its name, the last command of the run that declares it.
    declared: HashMap<String, usize>,
    /// The last instance of the run. Any later command may use it without naming it.
    instance: Option<usize>,
    /// The command that the draft is at.
    current: usize,
}

impl Ahead {
    /// The draft is about to start on the command `index`, the first of `commands`, which goes on
    /// with those after it. Give the workers what can be begun now.
    pub(super) fn extend<'s>(
        &mut self,
        board: &Board,
        index: usize,
        commands: impl Iterator<Item = (usize, BytePos, &'s [u8])>,
        at: &Position<'_>,
        public: &Engine,
    ) {
        self.current = index;
        while let Some(entry) = self.run.pop_front_if(|entry| entry.index < index) {
            if let Some(name) = &entry.declares
                && self.declared.get(name) == Some(&entry.index)
            {
                self.declared.remove(name);
            }
        }
        let grammar = at.grammar.active();
        let is_first =
            |entry: &Entry| entry.index == index && Arc::ptr_eq(&entry.stretch.grammar, &grammar);
        if !self.run.front().is_some_and(is_first) {
            self.run.clear();
            self.declared.clear();
            self.instance = None;
            self.next = Some(Rc::new(Stretch::here(at, &grammar)));
            self.stop = None;
        }
        let furthest = FURTHEST.min(PER_WORKER * lock(&board.pool).most);
        for (index, offset, source) in commands.skip(self.run.len()) {
            if self.run.len() > furthest || self.stop == Some(index) {
                break;
            }
            let Some(stretch) = self.next.clone() else {
                break;
            };
            let Some(step) = Step::of(source, &stretch, at, public, 4) else {
                self.stop = Some(index);
                break;
            };
            let entry = self.entry(index, offset, source, stretch, step);
            self.run.push_back(entry);
        }
        let first = self.run.front().map(|entry| Rc::clone(&entry.stretch));
        let mut now = None;
        for entry in self.run.iter_mut().skip(1) {
            if !entry.is_declaration
                || entry.begun.is_some()
                || entry.waits_for.is_some_and(|needed| needed >= index)
            {
                continue;
            }
            let (start, scopes) = now.get_or_insert_with(|| {
                let start = Rc::new(Start::new(at.engine, public));
                (start, Arc::new(at.scopes.clone()))
            });
            let stretch = entry.within.as_ref().unwrap_or(&entry.stretch);
            // Of the scopes that the draft is in it knows the latest.
            let scopes = match &first {
                Some(first) if Rc::ptr_eq(first, stretch) => scopes,
                _ => &stretch.scopes,
            };
            let task = Arc::new(Task::of(Some(Box::new(Work {
                source: Arc::clone(&entry.source),
                offset: entry.offset,
                grammar: Arc::clone(&stretch.grammar),
                last_scope: at.grammar.last_macro_scope(),
                scopes: Arc::clone(scopes),
                engine: at.engine.clone(),
                public: public.clone(),
                options: at.options.clone(),
                limits: at.limits.admission(),
                recovery: at.recovery,
            }))));
            entry.begun = Some(Begun {
                task: Arc::clone(&task),
                start: Rc::clone(start),
            });
            lock(&board.pool).submit_needed(entry.index, task);
        }
    }

    /// The command `source`, which is in `stretch` and does this `step`.
    fn entry(
        &mut self,
        index: usize,
        offset: BytePos,
        source: &[u8],
        stretch: Rc<Stretch>,
        step: Step<'_>,
    ) -> Entry {
        let (head, from, within) = match step {
            Step::Declares(head, from, within) => (head, from, within),
            Step::Moves(next) => {
                self.next = Some(next);
                (Head::NOTHING, 0, None)
            }
        };
        let source = &source[from..];
        let text = str::from_utf8(source).unwrap_or_default();
        // The draft does not do a theorem's proof.
        let needed = match head.kind {
            Kind::Nothing => "",
            Kind::Theorem => text.split(":=").next().unwrap_or(text),
            _ => text,
        };
        let named = words(needed)
            .filter_map(|word| self.declared.get(word).copied())
            .max();
        let entry = Entry {
            index,
            stretch,
            within,
            source: source.into(),
            offset: BytePos(offset.0 + from),
            is_declaration: !matches!(head.kind, Kind::Nothing | Kind::Other),
            declares: head.name.map(str::to_owned),
            waits_for: named.max(self.instance),
            begun: None,
        };
        if let Some(name) = &entry.declares {
            self.declared.insert(name.clone(), index);
        }
        if head.kind == Kind::Instance {
            self.instance = Some(index);
        }
        entry
    }

    /// The declaration `syntax`, which the draft is about to elaborate `here`, as far as it needs
    /// that, if somebody has done it. Also whether the draft would find just that, or is only
    /// likely to.
    pub(super) fn take(
        &mut self,
        board: &Board,
        syntax: &Syntax,
        here: &Here<'_>,
    ) -> Option<(Outline, bool)> {
        let entry = self
            .run
            .front_mut()
            .filter(|entry| entry.index == self.current)?;
        let Begun { task, start } = entry.begun.take()?;
        lock(&board.pool).needs(&task);
        let Sighted {
            syntax: read,
            place,
            outline,
            seen,
        } = *task.finish()?;
        let is_same = read == *syntax && place.is_like(here) && start.answers(&seen, here);
        let is_likely = is_same
            || read == *syntax
                && place.is_like(here)
                && start.is_likely(&seen, here)
                && !matches!(&outline, Outline::Definition(found) if elab::matcher::could_be_shared(
                    here.engine.environment(),
                    &found.elaborated.candidate.elaborated.matchers,
                ));
        lock(&board.pool).free_later((read, place, seen));
        is_likely.then_some((outline, is_same))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fln_parse::extensions::FileGrammar;

    #[test]
    fn the_first_words_say_what_a_command_declares() {
        for (source, kind, name) in [
            ("theorem a : True := trivial", Kind::Theorem, Some("a")),
            (
                "/-- doc -/\n@[simp, grind =] protected theorem x.a₁' : True := trivial",
                Kind::Theorem,
                Some("a₁'"),
            ),
            (
                "@[simp] -- why\n@[deprecated b (since := \"[2025]\")]\ntheorem a.{u} : True := b",
                Kind::Theorem,
                Some("a"),
            ),
            (
                "public abbrev f (n : Nat) := n",
                Kind::Definition,
                Some("f"),
            ),
            ("instance : Inhabited Nat := ⟨0⟩", Kind::Instance, None),
            (
                "instance i : Inhabited Nat := ⟨0⟩",
                Kind::Instance,
                Some("i"),
            ),
            ("theorem «a b» : True := trivial", Kind::Theorem, None),
            ("/-! # Part -/ -- end\n", Kind::Nothing, None),
            ("attribute [simp] a", Kind::Nothing, None),
            ("grind_pattern a => f x", Kind::Nothing, None),
            ("class inductive T : Prop", Kind::Other, Some("T")),
            ("structure A.T where", Kind::Other, Some("T")),
        ] {
            assert_eq!(head(source), Some(Head { kind, name }), "{source}");
        }
        for source in [
            "namespace A",
            "open A in\ntheorem a : True := trivial",
            "attribute [local simp] a",
            "attribute [-simp] a in\ntheorem b : True := trivial",
            "@[simp",
            "grind a",
            "partial def f : Nat := f",
            "/- no end",
        ] {
            assert_eq!(head(source), None, "{source}");
        }
    }

    #[test]
    fn a_command_waits_for_what_it_names_and_for_instances() {
        let mut ahead = Ahead::default();
        let file = FileGrammar::new(false, &[], None).unwrap();
        let stretch = Rc::new(Stretch {
            scopes: Arc::default(),
            syntax: file.scopes_after(None, &[]),
            grammar: file.grammar(),
        });
        let mut waits = Vec::new();
        for (index, source) in [
            "def f (n : Nat) := n",
            "theorem f_eq (n : Nat) : f n = n := rfl",
            "theorem g (n : Nat) : n = n := by exact f_eq n",
            "instance : Inhabited Nat := ⟨0⟩",
            "theorem h (n : Nat) : n = n := rfl",
        ]
        .into_iter()
        .enumerate()
        {
            let step = Step::Declares(head(source).unwrap(), 0, None);
            let stretch = Rc::clone(&stretch);
            let entry = ahead.entry(index, BytePos(0), source.as_bytes(), stretch, step);
            waits.push(entry.waits_for);
        }
        assert_eq!(waits, [None, Some(0), None, None, Some(3)]);
    }
}
