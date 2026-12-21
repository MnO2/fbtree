//! What the tree costs, in things that can be counted: allocations and nodes.
//! Unlike timings, these numbers are the same on every run and every machine.
//!
//! How full sequential inserts leave the nodes, and how often churn at the
//! front splits one, is tested in `model.rs`; that inserts keep the node
//! prefixes as long as possible, in `src/debug.rs`.

mod common;
use common::*;
use feature_btree::{FbTreeMap, NODE_CAPACITY};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

/// Global allocator that counts the live allocations of each thread and their
/// total size. (The tests of this file run in parallel, one thread each.)
struct Counting;

thread_local! {
    static LIVE: Cell<(isize, isize)> = const { Cell::new((0, 0)) };
}

fn count(allocations: isize, layout: Layout) {
    let bytes = allocations * layout.size() as isize;
    LIVE.with(|n| n.set((n.get().0 + allocations, n.get().1 + bytes)));
}

// SAFETY: forwards to the system allocator unchanged; only counts calls.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        count(1, layout);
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

/// Number of live allocations and of live bytes.
fn live() -> (isize, isize) {
    LIVE.with(Cell::get)
}

/// Number of leaves and of inner nodes, read off the printed shape of the tree.
fn count_nodes<V>(m: &FbTreeMap<V>) -> (usize, usize) {
    let shape = m.debug_shape();
    (shape.matches('[').count(), shape.matches('(').count())
}

/// A map holds one allocation per entry and one per node, and nothing else, at
/// any time. A node that is unlinked but not freed shows up at once, and one
/// that is freed with the wrong size when the map is gone.
#[test]
fn every_allocation_is_an_entry_or_a_node() {
    for (i, d) in ALL_DISTS.into_iter().enumerate() {
        let mut rng = Rng(900 + i as u64);
        let steps = 2000;
        let keys: Vec<_> = (0..steps).map(|_| gen_key(&mut rng, d)).collect();
        let before = live();
        let mut m = FbTreeMap::new();
        for (step, k) in keys.iter().enumerate() {
            // Grow, then drain.
            let ins_weight = if step < steps / 2 { 75 } else { 30 };
            let r = rng.below(100);
            if r < ins_weight {
                m.insert(k, step);
            } else if r < 85 {
                m.remove(k);
            } else if r < 93 {
                drop(m.pop_first());
            } else {
                drop(m.pop_last());
            }
            // The printed shape of the empty map has a pair of brackets, too.
            let (leaves, inner) = if m.is_empty() { (0, 0) } else { count_nodes(&m) };
            assert_eq!(
                live().0 - before.0,
                (m.len() + leaves + inner) as isize,
                "{d:?}, step {step}"
            );
            if step % 100 == 0 {
                let before = live();
                drop(m.clone());
                assert_eq!(live(), before, "{d:?}, step {step}: dropping a map leaks");
                let mut it = m.clone().into_iter();
                drop((it.next(), it.next_back()));
                drop(it);
                assert_eq!(live(), before, "{d:?}, step {step}: dropping IntoIter leaks");
            }
        }
        while m.pop_first().is_some() {}
        assert_eq!(live(), before, "{d:?}: an empty map holds memory");
    }
}

/// Nodes that become small must merge. Otherwise the tree would keep the size
/// it once had.
#[test]
fn removals_do_not_leave_a_trail_of_small_nodes() {
    // In ascending order, so that every leaf is full.
    let n = 300 * NODE_CAPACITY;
    let mut m: FbTreeMap<()> = (0..n).map(|i| (i.to_be_bytes(), ())).collect();
    let (full, _) = count_nodes(&m);
    assert_eq!(full, 300);
    // Take one key from each leaf in turn, so that they all shrink together and
    // no node ever has a neighbour that is much smaller than itself.
    let keep = NODE_CAPACITY.div_ceil(10);
    for offset in keep..NODE_CAPACITY {
        for i in (offset..n).step_by(NODE_CAPACITY) {
            assert!(m.remove(&i.to_be_bytes()).is_some());
        }
    }
    m.check_invariants();
    assert_eq!(m.len(), 300 * keep);
    let (leaves, _) = count_nodes(&m);
    println!("{leaves} leaves for {} keys", m.len());
    assert!(m.len() * 5 >= leaves * NODE_CAPACITY * 2, "less than 40% full");
}
