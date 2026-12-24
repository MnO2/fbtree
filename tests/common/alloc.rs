//! A global allocator that counts. A program that includes this file uses it:
//! `tests/cost.rs` and `benches/memory.rs`.
#![allow(dead_code)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

/// Counts the allocations of each thread. (The tests of a file run in parallel,
/// one thread each.)
struct Counting;

thread_local! {
    static LIVE: Cell<(isize, isize)> = const { Cell::new((0, 0)) };
    static MADE: Cell<usize> = const { Cell::new(0) };
}

fn count(allocations: isize, layout: Layout) {
    let bytes = allocations * layout.size() as isize;
    LIVE.with(|n| n.set((n.get().0 + allocations, n.get().1 + bytes)));
}

// SAFETY: forwards to the system allocator unchanged; only counts calls.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        count(1, layout);
        MADE.with(|n| n.set(n.get() + 1));
        // SAFETY: same contract as the caller's.
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        count(-1, layout);
        // SAFETY: same contract as the caller's.
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static GLOBAL: Counting = Counting;

/// Number of live allocations of this thread, and the bytes requested for them.
pub fn live() -> (isize, isize) {
    LIVE.with(Cell::get)
}

/// Number of allocations this thread has made so far.
pub fn made() -> usize {
    MADE.with(Cell::get)
}
