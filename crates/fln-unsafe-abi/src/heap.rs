//! The allocator that a process of ours takes its own memory from (plan §6.3): the terms, names,
//! tables and strings of the elaborator, the kernel and the checker.
//!
//! Lean objects do not come from here as such. Their heap (`membrane.rs`) has the pin's layout and
//! counts heartbeats, and asks this allocator for its pages like everybody else.
//!
//! Elaboration allocates and frees small blocks all the time, on many threads. So each thread
//! keeps the free blocks of each size in lists of its own (the magazines of Bonwick and Adams,
//! "Magazines and Vmem", 2001). A thread that has two full lists of a size gives one to a pool
//! that all threads share, and takes one from there before it asks for new memory. That makes the
//! usual case a few instructions without a lock, wherever the block was allocated.
//!
//! Rust says the size of a block when it frees it, so blocks have no header. Which list a block
//! belongs to follows from its [`Layout`] alone, which is the same at both ends of its life.
//!
//! Memory for small blocks is kept for later ones and not given back to the system.
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, UnsafeCell};
use std::ptr::null_mut;
use std::sync::atomic::{AtomicBool, Ordering};

/// Larger blocks than this come from the system.
const LARGEST: usize = 32 * 1024;
/// Where each slab begins, and so the greatest alignment served here.
const SLAB_ALIGN: usize = 64;
/// Up to here sizes are multiples of 8 bytes, and then there are four for each power of two.
const STEPPED: usize = 512;
/// 16, 24, …, 512. A free block needs two words.
const STEPS: usize = STEPPED / 8 - 1;
const CLASSES: usize = STEPS + 4 * (LARGEST.ilog2() - STEPPED.ilog2()) as usize;

const fn class_of(layout: Layout) -> Option<usize> {
    if layout.align() > SLAB_ALIGN || layout.size() > LARGEST {
        return None;
    }
    // Blocks lie at multiples of their size, so this aligns them.
    let size = layout.pad_to_align().size();
    if size <= STEPPED {
        let size = if size < 16 { 16 } else { size };
        return Some(size.div_ceil(8) - 2);
    }
    let last = size - 1;
    let power = last.ilog2();
    let quarter = (last >> (power - 2)) & 3;
    Some(STEPS + 4 * (power - STEPPED.ilog2()) as usize + quarter)
}

const fn block_bytes(class: usize) -> usize {
    if class < STEPS {
        return (class + 2) * 8;
    }
    let power = STEPPED << ((class - STEPS) / 4);
    power + power / 4 * ((class - STEPS) % 4 + 1)
}

struct Class {
    bytes: usize,
    /// How many blocks a full list has.
    full: usize,
}

static CLASS: [Class; CLASSES] = {
    let mut classes = [const { Class { bytes: 0, full: 0 } }; CLASSES];
    let mut class = 0;
    while class < CLASSES {
        let bytes = block_bytes(class);
        let full = 8192 / bytes;
        let full = if full < 4 { 4 } else { full };
        let full = if full > 128 { 128 } else { full };
        classes[class] = Class { bytes, full };
        class += 1;
    }
    classes
};

/// What a free block holds.
struct Free {
    next: *mut Free,
    /// In the pool, the first block of the next list.
    list: *mut Free,
}

/// The unused end of a chunk whose thread has ended.
struct Rest {
    next: *mut Rest,
    bytes: usize,
}

/// One thread's blocks of one size.
struct Bin {
    /// The blocks freed last, which are handed out first.
    loaded: Cell<*mut Free>,
    /// No fewer than `loaded` has.
    held: Cell<usize>,
    /// Another list, which was full, or none.
    spare: Cell<*mut Free>,
    /// The blocks at the end of the last slab that were never handed out.
    fresh: Cell<*mut u8>,
    fresh_blocks: Cell<usize>,
    slabs: Cell<u32>,
}

struct Heap {
    bins: [Bin; CLASSES],
    /// What is left of the last chunk.
    chunk: Cell<*mut u8>,
    chunk_bytes: Cell<usize>,
    chunks: Cell<u32>,
    watched: Cell<bool>,
}

thread_local! {
    // Without a destructor, so that a block can be freed however late the thread does it.
    static HEAP: Heap = const { Heap::new() };
    static WATCH: Watch = const { Watch };
}

/// Notices the end of a thread.
struct Watch;

impl Drop for Watch {
    fn drop(&mut self) {
        HEAP.with(Heap::leave);
    }
}

// UNSAFE-LEDGER: FLN-UL-0738
#[allow(unsafe_code)]
impl Heap {
    const fn new() -> Self {
        Self {
            bins: [const {
                Bin {
                    loaded: Cell::new(null_mut()),
                    held: Cell::new(0),
                    spare: Cell::new(null_mut()),
                    fresh: Cell::new(null_mut()),
                    fresh_blocks: Cell::new(0),
                    slabs: Cell::new(0),
                }
            }; CLASSES],
            chunk: Cell::new(null_mut()),
            chunk_bytes: Cell::new(0),
            chunks: Cell::new(0),
            watched: Cell::new(false),
        }
    }

    /// A block of `class` that nobody else has, or null.
    #[inline]
    fn take(&self, class: usize) -> *mut u8 {
        let bin = &self.bins[class];
        let first = bin.loaded.get();
        if first.is_null() {
            return self.take_elsewhere(class);
        }
        // SAFETY: a block in a list is free, belongs to the list alone and holds a `Free`.
        let next = unsafe { (*first).next };
        // Whoever takes that one reads and writes it at once, and it is seldom in a cache.
        std::hint::prefetch_write(next, std::hint::Locality::L1);
        bin.loaded.set(next);
        bin.held.set(bin.held.get().saturating_sub(1));
        first.cast()
    }

    #[cold]
    #[inline(never)]
    fn take_elsewhere(&self, class: usize) -> *mut u8 {
        self.watch();
        let bin = &self.bins[class];
        let mut list = bin.spare.replace(null_mut());
        if list.is_null() && bin.fresh_blocks.get() == 0 {
            list = POOL.lists[class].with(|lists| {
                let first = *lists;
                if !first.is_null() {
                    // SAFETY: as in `take`; and in the pool `list` is set too.
                    *lists = unsafe { (*first).list };
                }
                first
            });
        }
        if !list.is_null() {
            // SAFETY: as in `take`.
            bin.loaded.set(unsafe { (*list).next });
            bin.held.set(CLASS[class].full - 1);
            return list.cast();
        }
        if bin.fresh_blocks.get() == 0 && !self.add_slab(class) {
            return null_mut();
        }
        let block = bin.fresh.get();
        bin.fresh_blocks.set(bin.fresh_blocks.get() - 1);
        bin.fresh.set(block.wrapping_add(CLASS[class].bytes));
        block
    }

    /// Keep `block` for the next one who asks for `class`.
    ///
    /// # Safety
    ///
    /// `block` came from `take(class)` of some thread, and nobody uses it any more.
    #[inline]
    unsafe fn give(&self, class: usize, block: *mut u8) {
        let bin = &self.bins[class];
        let block = block.cast::<Free>();
        let next = bin.loaded.get();
        // SAFETY: the block is ours now. It has at least two words and is aligned for them.
        unsafe { (*block).next = next };
        bin.loaded.set(block);
        let held = if next.is_null() {
            1
        } else {
            bin.held.get() + 1
        };
        bin.held.set(held);
        if held >= CLASS[class].full {
            self.put_away(class);
        }
    }

    #[cold]
    #[inline(never)]
    fn put_away(&self, class: usize) {
        self.watch();
        let bin = &self.bins[class];
        let full = bin.loaded.replace(null_mut());
        Self::share(class, bin.spare.replace(full));
    }

    /// Give a list to the pool.
    fn share(class: usize, list: *mut Free) {
        if !list.is_null() {
            POOL.lists[class].with(|lists| {
                // SAFETY: the list is ours until it is in the pool.
                unsafe { (*list).list = *lists };
                *lists = list;
            });
        }
    }

    /// The first slabs of a size are small, because many threads need few blocks.
    fn add_slab(&self, class: usize) -> bool {
        let bin = &self.bins[class];
        let bytes = CLASS[class].bytes;
        let slabs = bin.slabs.get();
        let blocks = ((1024 << slabs.min(6)) / bytes).max(1);
        let slab = self.cut((blocks * bytes).next_multiple_of(SLAB_ALIGN));
        if slab.is_null() {
            return false;
        }
        bin.slabs.set(slabs.saturating_add(1));
        bin.fresh.set(slab);
        bin.fresh_blocks.set(blocks);
        true
    }

    /// New memory of `bytes`, a multiple of [`SLAB_ALIGN`] and at most 64 KiB, or null.
    fn cut(&self, bytes: usize) -> *mut u8 {
        if self.chunk_bytes.get() < bytes {
            self.leave_chunk();
            let rest = POOL.rests.with(|rests| {
                let first = *rests;
                // SAFETY: a rest in the pool is unused memory that holds a `Rest`.
                if !first.is_null() && unsafe { (*first).bytes } >= bytes {
                    // SAFETY: as above.
                    *rests = unsafe { (*first).next };
                    return first;
                }
                null_mut()
            });
            let (chunk, size) = if rest.is_null() {
                let size = (64 * 1024) << (2 * self.chunks.get()).min(5);
                self.chunks.set(self.chunks.get().saturating_add(1));
                (new_chunk(size), size)
            } else {
                // SAFETY: as above, and nobody else has it now.
                (rest.cast(), unsafe { (*rest).bytes })
            };
            if chunk.is_null() {
                return chunk;
            }
            self.chunk.set(chunk);
            self.chunk_bytes.set(size);
        }
        let cut = self.chunk.get();
        self.chunk.set(cut.wrapping_add(bytes));
        self.chunk_bytes.set(self.chunk_bytes.get() - bytes);
        cut
    }

    fn leave_chunk(&self) {
        let bytes = self.chunk_bytes.replace(0);
        let rest = self.chunk.replace(null_mut()).cast::<Rest>();
        if bytes >= SLAB_ALIGN {
            POOL.rests.with(|rests| {
                // SAFETY: this much of the chunk was never cut, so it is ours. It is aligned to
                // `SLAB_ALIGN`, as a chunk and all that is cut from it are.
                unsafe {
                    rest.write(Rest {
                        next: *rests,
                        bytes,
                    });
                }
                *rests = rest;
            });
        }
    }

    fn watch(&self) {
        if !self.watched.replace(true) {
            // It fails if the thread is ending. Then its last few blocks are lost.
            let _ = WATCH.try_with(|_| ());
        }
    }

    /// Leave everything to the other threads.
    fn leave(&self) {
        for (class, bin) in self.bins.iter().enumerate() {
            Self::share(class, bin.loaded.replace(null_mut()));
            Self::share(class, bin.spare.replace(null_mut()));
            let Class { bytes, full } = CLASS[class];
            let mut left = bin.fresh_blocks.replace(0);
            let mut fresh = bin.fresh.get();
            while left > 0 {
                let mut list = null_mut::<Free>();
                for _ in 0..left.min(full) {
                    let block = fresh.cast::<Free>();
                    // SAFETY: a block that was never handed out is as good as a free one.
                    unsafe { (*block).next = list };
                    list = block;
                    fresh = fresh.wrapping_add(bytes);
                }
                left -= left.min(full);
                Self::share(class, list);
            }
        }
        self.leave_chunk();
    }
}

fn new_chunk(size: usize) -> *mut u8 {
    #[cfg(test)]
    tests::CHUNKS.fetch_add(1, Ordering::Relaxed);
    system_memory(size)
}

// UNSAFE-LEDGER: FLN-UL-0739
#[allow(unsafe_code)]
fn system_memory(size: usize) -> *mut u8 {
    match Layout::from_size_align(size, 4096) {
        // SAFETY: the size is not zero.
        Ok(layout) if size > 0 => unsafe { System.alloc(layout) },
        _ => null_mut(),
    }
}

/// What threads leave to each other.
struct Pool {
    lists: [Locked<*mut Free>; CLASSES],
    rests: Locked<*mut Rest>,
}

static POOL: Pool = Pool {
    lists: [const { Locked::new(null_mut()) }; CLASSES],
    rests: Locked::new(null_mut()),
};

/// A value for one thread at a time, and never for longer than a few instructions. `Mutex` does
/// not promise that it never allocates.
struct Locked<T> {
    taken: AtomicBool,
    value: UnsafeCell<T>,
}

// UNSAFE-LEDGER: FLN-UL-0740
#[allow(unsafe_code)]
// SAFETY: `with` gives the value to one thread at a time. What the pointers in the pool lead to
// belongs to the pool, and to one thread again once that has taken them out.
unsafe impl<T> Sync for Locked<T> {}

impl<T> Locked<T> {
    const fn new(value: T) -> Self {
        Self {
            taken: AtomicBool::new(false),
            value: UnsafeCell::new(value),
        }
    }

    // UNSAFE-LEDGER: FLN-UL-0741
    #[allow(unsafe_code)]
    fn with<R>(&self, work: impl FnOnce(&mut T) -> R) -> R {
        let mut tries = 0u32;
        while self.taken.swap(true, Ordering::Acquire) {
            while self.taken.load(Ordering::Relaxed) {
                tries = tries.wrapping_add(1);
                if tries.is_multiple_of(64) {
                    std::thread::yield_now();
                } else {
                    std::hint::spin_loop();
                }
            }
        }
        // SAFETY: `taken` was false and is true now, so no other thread is here. `work` neither
        // panics nor comes back to this value: each caller in this file only links pointers.
        let result = work(unsafe { &mut *self.value.get() });
        self.taken.store(false, Ordering::Release);
        result
    }
}

/// See the module. For `#[global_allocator]` in a program.
pub struct ProcessHeap;

// UNSAFE-LEDGER: FLN-UL-0742
#[allow(unsafe_code)]
// SAFETY: a block of `take(class)` has `block_bytes(class)` bytes, which is no less than the
// layout asks for, lies at a multiple of that size from a slab's start and so has its alignment,
// and is in no list. The class depends on the layout alone, which is the same when the block is
// freed. Nothing here panics: every class is less than `CLASSES`. All else is left to `System`.
unsafe impl GlobalAlloc for ProcessHeap {
    #[inline]
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        match class_of(layout) {
            Some(class) => HEAP.with(|heap| heap.take(class)),
            // SAFETY: as the caller promised.
            None => unsafe { System.alloc(layout) },
        }
    }

    #[inline]
    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        match class_of(layout) {
            // SAFETY: as the caller promised, the block came from `alloc` with this layout.
            Some(class) => HEAP.with(|heap| unsafe { heap.give(class, block) }),
            // SAFETY: as above.
            None => unsafe { System.dealloc(block, layout) },
        }
    }

    #[inline]
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        if class_of(layout).is_none() {
            // SAFETY: as the caller promised.
            return unsafe { System.alloc_zeroed(layout) };
        }
        // SAFETY: as the caller promised.
        let block = unsafe { self.alloc(layout) };
        if !block.is_null() {
            // SAFETY: the block has at least this many bytes and is ours to hand out.
            unsafe { block.write_bytes(0, layout.size()) };
        }
        block
    }

    #[inline]
    unsafe fn realloc(&self, block: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        // SAFETY: the caller promised that `size`, rounded up to the alignment, is no overflow.
        let new = unsafe { Layout::from_size_align_unchecked(size, layout.align()) };
        match (class_of(layout), class_of(new)) {
            // SAFETY: as the caller promised.
            (None, None) => unsafe { System.realloc(block, layout, size) },
            (from, to) if from == to => block,
            _ => {
                // SAFETY: `size` is not zero; both blocks have the bytes that are copied, and the
                // old one is given up only when the new one has them.
                unsafe {
                    let moved = self.alloc(new);
                    if !moved.is_null() {
                        moved.copy_from_nonoverlapping(block, layout.size().min(size));
                        self.dealloc(block, layout);
                    }
                    moved
                }
            }
        }
    }
}

#[cfg(test)]
// UNSAFE-LEDGER: FLN-UL-0743
#[allow(unsafe_code)]
mod tests {
    use super::*;
    use std::sync::atomic::AtomicUsize;
    use std::sync::mpsc::channel;

    pub(super) static CHUNKS: AtomicUsize = AtomicUsize::new(0);

    fn layout(size: usize, align: usize) -> Layout {
        Layout::from_size_align(size, align).unwrap()
    }

    #[test]
    fn each_layout_has_the_smallest_class_that_holds_it() {
        assert_eq!(block_bytes(0), 16);
        assert_eq!(block_bytes(CLASSES - 1), LARGEST);
        for class in 1..CLASSES {
            assert!(block_bytes(class) > block_bytes(class - 1));
        }
        for align in [1, 2, 4, 8, 16, 32, 64] {
            for size in 1..=LARGEST {
                let class = class_of(layout(size, align)).unwrap();
                let needed = size.next_multiple_of(align);
                let bytes = block_bytes(class);
                assert!(bytes >= needed && bytes.is_multiple_of(align));
                assert!(class == 0 || block_bytes(class - 1) < needed);
                assert!(bytes <= (needed + 7).max(16).max(needed + needed / 4));
            }
            assert_eq!(class_of(layout(LARGEST + 1, align)), None);
        }
        assert_eq!(class_of(layout(8, 128)), None);
    }

    /// A block with something in it that nobody else would write there.
    struct Held {
        block: *mut u8,
        layout: Layout,
        mark: u8,
    }

    // SAFETY: a block may be used and freed on another thread than it was allocated on.
    unsafe impl Send for Held {}

    impl Held {
        fn new(layout: Layout, mark: u8, zeroed: bool) -> Self {
            // SAFETY: the size is not zero, and the bytes written and read are the block's.
            unsafe {
                let block = if zeroed {
                    ProcessHeap.alloc_zeroed(layout)
                } else {
                    ProcessHeap.alloc(layout)
                };
                assert!(!block.is_null() && block.addr().is_multiple_of(layout.align()));
                if zeroed {
                    let bytes = std::slice::from_raw_parts(block, layout.size());
                    assert!(bytes.iter().all(|byte| *byte == 0));
                }
                block.write_bytes(mark, layout.size());
                Self {
                    block,
                    layout,
                    mark,
                }
            }
        }

        fn check(&self) {
            // SAFETY: `new` or `resize` has written all of them.
            let bytes = unsafe { std::slice::from_raw_parts(self.block, self.layout.size()) };
            assert!(bytes.iter().all(|byte| *byte == self.mark));
        }

        fn resize(&mut self, size: usize) {
            self.check();
            // SAFETY: the block is live and has this layout.
            unsafe {
                self.block = ProcessHeap.realloc(self.block, self.layout, size);
                assert!(!self.block.is_null());
                let kept = std::slice::from_raw_parts(self.block, size.min(self.layout.size()));
                assert!(kept.iter().all(|byte| *byte == self.mark));
                self.block.write_bytes(self.mark, size);
            }
            self.layout = layout(size, self.layout.align());
        }
    }

    impl Drop for Held {
        fn drop(&mut self) {
            self.check();
            // SAFETY: nobody uses it any more.
            unsafe { ProcessHeap.dealloc(self.block, self.layout) };
        }
    }

    /// Threads that allocate, resize and free blocks of all sizes and hand some to each other.
    #[test]
    fn live_blocks_never_share_a_byte() {
        const THREADS: usize = 4;
        let steps = if cfg!(miri) { 300 } else { 60_000 };
        let (senders, receivers): (Vec<_>, Vec<_>) =
            (0..THREADS).map(|_| channel::<Held>()).unzip();
        std::thread::scope(|scope| {
            for (thread, receiver) in receivers.into_iter().enumerate() {
                let senders = senders.clone();
                scope.spawn(move || {
                    let mut state = 0x9e37_79b9_7f4a_7c15_u64 ^ (thread as u64 + 1);
                    let mut random = |below: usize| {
                        state ^= state << 13;
                        state ^= state >> 7;
                        state ^= state << 17;
                        usize::try_from(state % below as u64).unwrap()
                    };
                    let mut held: Vec<Held> = Vec::new();
                    for step in 0..steps {
                        let size = 1 + match random(8) {
                            0 => random(LARGEST + 4096),
                            1 | 2 => random(2048),
                            _ => random(128),
                        };
                        match random(10) {
                            0..5 => {
                                let layout = layout(size, 1 << random(8));
                                held.push(Held::new(layout, step as u8, random(8) == 0));
                            }
                            5 if !held.is_empty() => {
                                let at = random(held.len());
                                held[at].resize(size);
                            }
                            6 if !held.is_empty() => {
                                let block = held.swap_remove(random(held.len()));
                                let _ = senders[random(THREADS)].send(block);
                            }
                            _ if !held.is_empty() => drop(held.swap_remove(random(held.len()))),
                            _ => {}
                        }
                        if step % 16 == 0 {
                            held.extend(receiver.try_iter());
                        }
                        if held.len() > 2000 {
                            held.truncate(500);
                        }
                    }
                });
            }
        });
    }

    #[test]
    fn a_thread_that_ends_leaves_its_memory_to_the_next() {
        let one_thread = || {
            std::thread::spawn(|| {
                let blocks: Vec<_> = (0..400)
                    .map(|at| Held::new(layout(8 * (1 + at % 40), 8), 7, false))
                    .collect();
                // Some are freed here and some after the thread's own heap was last looked at.
                drop(blocks);
            })
            .join()
            .unwrap();
        };
        one_thread();
        let before = CHUNKS.load(Ordering::Relaxed);
        let threads = if cfg!(miri) { 5 } else { 500 };
        for _ in 0..threads {
            one_thread();
        }
        // Another test may be running, but it does not start a thread for each of these.
        assert!(CHUNKS.load(Ordering::Relaxed) - before < threads / 2);
    }

    /// Blocks that one thread only allocates and another only frees come back to the first.
    #[test]
    fn blocks_freed_elsewhere_are_used_again() {
        let layout = layout(48, 8);
        let (sender, receiver) = channel::<Held>();
        let rounds = if cfg!(miri) { 2_000 } else { 200_000 };
        let (done, is_done) = channel();
        let before = CHUNKS.load(Ordering::Relaxed);
        std::thread::scope(|scope| {
            scope.spawn(move || {
                for block in receiver {
                    drop(block);
                    let _ = done.send(());
                }
            });
            for round in 0..rounds {
                sender.send(Held::new(layout, round as u8, false)).unwrap();
                if round >= 1000 {
                    is_done.recv().unwrap();
                }
            }
            drop(sender);
        });
        // All of them at once would take five times this.
        let most = rounds * 48 / 5 / (2 * 1024 * 1024) + 40;
        assert!(CHUNKS.load(Ordering::Relaxed) - before < most);
    }
}
