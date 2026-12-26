//! What of a grammar belongs to the thread that parses with it.
//!
//! An [`ActiveGrammar`](super::ActiveGrammar) does not change once it is built, so any number of
//! threads can parse with it. Two things around it do change. The trees of the commands parsed
//! last are kept by each thread for itself. The macro scopes a file has taken are counted for the
//! file as a whole, by the thread that has its turn; a thread that expands a command before its
//! turn counts apart ([`MacroScopes::rehearse`]).
use super::LastCommand;
use std::cell::{Cell, RefCell};
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

/// How many macro scopes a file has taken, shared by every grammar built from it.
#[derive(Debug, Clone)]
pub(super) struct MacroScopes(Arc<AtomicU64>);

thread_local! {
    /// The count that this thread rehearses with, and the address of the one it stands in for.
    static REHEARSAL: Cell<Option<(usize, u64)>> = const { Cell::new(None) };
}

impl MacroScopes {
    pub(super) fn taken(count: u64) -> Self {
        Self(Arc::new(AtomicU64::new(count)))
    }

    fn address(&self) -> usize {
        Arc::as_ptr(&self.0) as usize
    }

    pub(super) fn get(&self) -> u64 {
        match REHEARSAL.get() {
            Some((of, count)) if of == self.address() => count,
            _ => self.0.load(Ordering::Relaxed),
        }
    }

    pub(super) fn set(&self, count: u64) {
        match REHEARSAL.get() {
            Some((of, _)) if of == self.address() => REHEARSAL.set(Some((of, count))),
            _ => self.0.store(count, Ordering::Relaxed),
        }
    }

    /// Run `work` on this thread as if `last` scopes were taken. The file's own count is neither
    /// read nor written. Also how many are taken after it. Rehearsals of two files do not nest.
    pub(super) fn rehearse<R>(&self, last: u64, work: impl FnOnce() -> R) -> (R, u64) {
        struct Restore(Option<(usize, u64)>);
        impl Drop for Restore {
            fn drop(&mut self) {
                REHEARSAL.set(self.0);
            }
        }
        let _restore = Restore(REHEARSAL.replace(Some((self.address(), last))));
        let result = work();
        (result, self.get())
    }
}

/// Names the lists of [`RECENT`] that belong to one grammar.
#[derive(Debug)]
pub(super) struct RecentCommands(u64);

/// A thread that goes back and forth between more grammars than this parses some commands again.
const GRAMMARS: usize = 8;

type Recent = Vec<(u64, Vec<Rc<LastCommand>>)>;

thread_local! {
    /// By grammar, the one used last at the end.
    static RECENT: RefCell<Recent> = const { RefCell::new(Vec::new()) };
}

impl Default for RecentCommands {
    fn default() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        Self(NEXT.fetch_add(1, Ordering::Relaxed))
    }
}

impl RecentCommands {
    /// What this thread parsed last, the latest at the end.
    pub(super) fn list(&self) -> Vec<Rc<LastCommand>> {
        RECENT.with_borrow(|recent| {
            recent
                .iter()
                .rfind(|(of, _)| *of == self.0)
                .map(|(_, commands)| commands.clone())
                .unwrap_or_default()
        })
    }

    pub(super) fn last(&self) -> Option<Rc<LastCommand>> {
        RECENT.with_borrow(|recent| {
            let (_, commands) = recent.iter().rfind(|(of, _)| *of == self.0)?;
            commands.last().map(Rc::clone)
        })
    }

    pub(super) fn update(&self, change: impl FnOnce(&mut Vec<Rc<LastCommand>>)) {
        RECENT.with_borrow_mut(|recent| {
            let mut commands = match recent.iter().rposition(|(of, _)| *of == self.0) {
                Some(at) => recent.remove(at).1,
                None => {
                    if recent.len() == GRAMMARS {
                        recent.remove(0);
                    }
                    Vec::new()
                }
            };
            change(&mut commands);
            recent.push((self.0, commands));
        });
    }
}

impl Drop for RecentCommands {
    /// Other threads let go of theirs as they come to use other grammars.
    fn drop(&mut self) {
        // A grammar can outlive this thread's list when the thread ends.
        let _ = RECENT.try_with(|recent| {
            recent.borrow_mut().retain(|(of, _)| *of != self.0);
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_rehearsal_counts_apart_on_its_own_thread() {
        let file = MacroScopes::taken(3);
        let shared = file.clone();
        let other = MacroScopes::taken(40);
        let (seen, after) = file.rehearse(10, || {
            shared.set(shared.get() + 2);
            other.set(other.get() + 1);
            let elsewhere = std::thread::scope(|scope| {
                scope.spawn(|| shared.get()).join().expect("reads a count")
            });
            (shared.get(), elsewhere)
        });
        assert_eq!((seen, after), ((12, 3), 12));
        assert_eq!((file.get(), shared.get(), other.get()), (3, 3, 41));
        shared.set(5);
        assert_eq!(file.get(), 5);
    }

    #[test]
    fn a_grammar_can_be_used_by_several_threads() {
        fn shared<T: Send + Sync>() {}
        shared::<super::super::ActiveGrammar>();
    }
}
