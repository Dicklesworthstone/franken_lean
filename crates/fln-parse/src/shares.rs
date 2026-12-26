//! Work on independent items, shared out among threads. The results come in the order of the items,
//! so the number of threads cannot be told from them.
#![forbid(unsafe_code)]

use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Mutex, PoisonError};
use std::thread::Scope;

/// As deep as the command loop's own stack: the items can be terms and syntax of any depth.
const STACK_BYTES: usize = 64 * 1024 * 1024;

/// Starts the two helpers that `number` starts, of the helpers `1..end`. Each starts two others
/// before it takes part, so that no thread has to start them all: that takes about a millisecond
/// for each while others are asking for memory.
fn start_helpers<'scope>(
    scope: &'scope Scope<'scope, '_>,
    number: usize,
    end: usize,
    is_work_left: &'scope (impl Fn() -> bool + Sync),
    take_part: &'scope (impl Fn() + Sync),
) {
    for helper in [2 * number + 1, 2 * number + 2] {
        if helper >= end || !is_work_left() {
            return;
        }
        let started = std::thread::Builder::new()
            .name("fln-share".to_owned())
            .stack_size(STACK_BYTES)
            .spawn_scoped(scope, move || {
                start_helpers(scope, helper, end, is_work_left, take_part);
                take_part();
            });
        // The threads there are do the rest.
        if started.is_err() {
            return;
        }
    }
}

/// A share that no thread has taken yet, and what its work comes to.
type Share<'items, T, R> = (Mutex<Option<&'items mut [T]>>, Mutex<Option<R>>);

/// Run `work` on every item's share, on this thread and on up to `workers` others. A share has at
/// least `least` items, unless there are fewer. The results are in the order of the shares.
pub fn in_shares<T: Send, R: Send>(
    items: &mut [T],
    workers: usize,
    least: usize,
    work: impl Fn(&mut [T]) -> R + Sync,
) -> Vec<R> {
    // Several for each thread, so that one with much to do does not hold up the rest.
    let most = if workers == 0 { 1 } else { 4 * (workers + 1) };
    let share = items.len().div_ceil(most).max(least).max(1);
    let shares: Vec<Share<'_, T, R>> = items
        .chunks_mut(share)
        .map(|share| (Mutex::new(Some(share)), Mutex::new(None)))
        .collect();
    let next = AtomicUsize::new(0);
    let take_part = || {
        while let Some((share, result)) = shares.get(next.fetch_add(1, Ordering::Relaxed)) {
            let share = share.lock().unwrap_or_else(PoisonError::into_inner).take();
            let done = share.map(&work);
            *result.lock().unwrap_or_else(PoisonError::into_inner) = done;
        }
    };
    let is_work_left = || next.load(Ordering::Relaxed) < shares.len();
    std::thread::scope(|scope| {
        let end = shares.len().min(workers + 1);
        start_helpers(scope, 0, end, &is_work_left, &take_part);
        take_part();
    });
    // A panic in one of them has gone on in this thread by now.
    shares
        .into_iter()
        .filter_map(|(_, result)| result.into_inner().unwrap_or_else(PoisonError::into_inner))
        .collect()
}

/// How many threads to start for a table that is read once.
pub fn readers() -> usize {
    std::thread::available_parallelism().map_or(0, |threads| (threads.get() - 1).min(7))
}

/// `read` of every row of a table, in the order of the rows. What it finds must depend on nothing
/// but the row and what is there already: a table of thousands of rows, as the imports of a file
/// leave it, is shared out among threads, `least` rows or more to each share.
pub fn read_rows<T: Copy + Send, R: Send>(
    rows: impl Iterator<Item = T>,
    least: usize,
    read: impl Fn(T) -> R + Sync,
) -> Vec<R> {
    let mut rows: Vec<T> = rows.collect();
    if rows.len() < 2 * least {
        return rows.into_iter().map(read).collect();
    }
    let parts = in_shares(&mut rows, readers(), least, |part| {
        part.iter().map(|row| read(*row)).collect::<Vec<R>>()
    });
    parts.into_iter().flatten().collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rows_are_read_in_their_order_whether_or_not_they_are_shared_out() {
        let read = |row: usize| (!row.is_multiple_of(7)).then_some(row * 2);
        for rows in [0, 1, 99, 100, 199, 200, 10_000] {
            let expected: Vec<_> = (0..rows).map(read).collect();
            assert_eq!(read_rows(0..rows, 100, read), expected);
        }
    }

    #[test]
    fn every_item_is_worked_on_once_and_the_results_are_in_order() {
        for items in [0, 1, 7, 64, 1000] {
            for workers in [0, 1, 3, 40] {
                for least in [0, 1, 100] {
                    let mut values: Vec<usize> = (0..items).collect();
                    let shown = in_shares(&mut values, workers, least, |share| {
                        for value in share.iter_mut() {
                            *value += 1;
                        }
                        share.to_vec()
                    });
                    let expected: Vec<usize> = (1..=items).collect();
                    assert_eq!(values, expected);
                    assert_eq!(shown.concat(), expected, "{items} {workers} {least}");
                    assert!(shown.iter().rev().skip(1).all(|share| share.len() >= least));
                    assert!(workers > 0 || shown.len() <= 1);
                }
            }
        }
    }

    #[test]
    #[should_panic(expected = "a scoped thread panicked")]
    fn a_panic_is_not_lost() {
        let caller = std::thread::current().id();
        // One item for each of two threads, and neither ends before both have begun.
        let both = std::sync::Barrier::new(2);
        in_shares(&mut [0, 1], 1, 1, |_| {
            both.wait();
            assert_eq!(std::thread::current().id(), caller, "on the other thread");
        });
    }
}
