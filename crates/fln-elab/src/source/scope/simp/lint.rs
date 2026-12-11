//! Linter side-channel for `linter.unusedSimpArgs` (vendored
//! `src/Lean/Linter/UnusedSimpArgs.lean`, `src/Lean/Elab/Tactic/Simp.lean:690-745`).
//!
//! Carries presentation-only per-invocation usage masks from `simp`/`simp_all`
//! elaboration to the command linter. Never affects admission, caching, or
//! elaboration verdicts.
use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

/// Cap on distinct `simp` call sites tracked per command.
const MAX_SITES: usize = 1024;

/// Usage and source span of one explicit argument inside `simp [...]` / `simp_all [...]`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SimpArgUsage {
    /// Start byte offset of the argument syntax (command-local normalized offset).
    pub start: usize,
    /// End byte offset of the argument syntax (command-local normalized offset).
    pub end: usize,
    /// Whether this argument is a `simpLemma` with a reverse arrow (`←` / `<-`).
    pub is_inv: bool,
    /// Whether this argument was used (or is an unwarned form like `-foo` or `*`).
    pub used: bool,
}

/// Aggregated usage for one `simp` / `simp_all` tactic call site in a command.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SimpCallLint {
    /// Start byte offset of the tactic node (command-local normalized offset).
    pub tactic_start: usize,
    /// End byte offset of the tactic node (command-local normalized offset).
    pub tactic_end: usize,
    /// Start byte offset of the `[` atom in `[...]`.
    pub params_start: usize,
    /// End byte offset of the `]` atom in `[...]`.
    pub params_end: usize,
    /// True for `simp_all`, false for `simp`.
    pub is_simp_all: bool,
    /// Per-argument usage mask in source order.
    pub args: Vec<SimpArgUsage>,
    /// True if any execution of this call site fell outside the exact pin model or
    /// disagreed with this engine's simplifier. Poisoned call sites emit no warnings
    /// rather than risking a false positive.
    pub poisoned: bool,
}

/// Thread-safe per-command accumulator for [`SimpCallLint`] observations.
#[derive(Debug, Clone, Default)]
pub struct SimpArgLintSink(Arc<Mutex<BTreeMap<(usize, usize), SimpCallLint>>>);

impl SimpArgLintSink {
    pub fn new() -> Self {
        Self::default()
    }

    /// Merge a completed elaboration's observations into this command's sink.
    /// Repeated executions of the same `(tactic_start, tactic_end)` (e.g. via
    /// `<;>` or `all_goals`) combine masks with logical OR, matching Lean's
    /// `Array.zipWith (· || ·)` (`UnusedSimpArgs.lean:69`), while any poisoned or
    /// mismatched execution poisons that call site permanently.
    pub fn record_all(&self, entries: &[SimpCallLint]) {
        if entries.is_empty() {
            return;
        }
        let mut map = self
            .0
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        for incoming in entries {
            let key = (incoming.tactic_start, incoming.tactic_end);
            if let Some(existing) = map.get_mut(&key) {
                if existing.poisoned
                    || incoming.poisoned
                    || existing.args.len() != incoming.args.len()
                    || existing.params_start != incoming.params_start
                    || existing.params_end != incoming.params_end
                    || existing.is_simp_all != incoming.is_simp_all
                {
                    existing.poisoned = true;
                } else {
                    for (dst, src) in existing.args.iter_mut().zip(&incoming.args) {
                        if dst.start != src.start || dst.end != src.end {
                            existing.poisoned = true;
                            break;
                        }
                        dst.used |= src.used;
                    }
                }
            } else if map.len() < MAX_SITES {
                map.insert(key, incoming.clone());
            }
        }
    }

    /// Drain all collected call sites in ascending `(tactic_start, tactic_end)` order.
    pub fn take(&self) -> Vec<SimpCallLint> {
        let mut map = self
            .0
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        std::mem::take(&mut *map).into_values().collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample(used0: bool, used1: bool, poisoned: bool) -> SimpCallLint {
        SimpCallLint {
            tactic_start: 10,
            tactic_end: 25,
            params_start: 15,
            params_end: 25,
            is_simp_all: false,
            args: vec![
                SimpArgUsage {
                    start: 16,
                    end: 19,
                    is_inv: false,
                    used: used0,
                },
                SimpArgUsage {
                    start: 21,
                    end: 24,
                    is_inv: true,
                    used: used1,
                },
            ],
            poisoned,
        }
    }

    #[test]
    fn repeated_executions_or_merge_usage_masks() {
        let sink = SimpArgLintSink::new();
        sink.record_all(&[sample(true, false, false), sample(false, true, false)]);
        let rows = sink.take();
        assert_eq!(rows.len(), 1);
        assert!(!rows[0].poisoned);
        assert!(rows[0].args[0].used);
        assert!(rows[0].args[1].used);
    }

    #[test]
    fn poison_propagates_across_repeated_executions() {
        let sink = SimpArgLintSink::new();
        sink.record_all(&[sample(false, false, false), sample(false, false, true)]);
        let rows = sink.take();
        assert_eq!(rows.len(), 1);
        assert!(rows[0].poisoned);
    }
}
