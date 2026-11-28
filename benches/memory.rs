//! Memory overhead per key of `FbTreeSet` against
//! `std::collections::BTreeSet<Box<[u8]>>`, measured with a counting
//! allocator.
//!
//! ```text
//! cargo bench --bench memory
//! ```
//!
//! "Overhead" is everything the container allocates beyond the key bytes
//! themselves, in bytes *requested* from the allocator (the allocator's own
//! rounding and bookkeeping come on top and depend on the allocator).
//! `docs/benchmarks.md` records the published results.

use feature_btree::FbTreeSet;
use std::alloc::{GlobalAlloc, Layout, System};
use std::collections::BTreeSet;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

/// Global allocator that tracks the number of live requested bytes.
struct Counting;
static LIVE: AtomicUsize = AtomicUsize::new(0);

// SAFETY: forwards to the system allocator unchanged; only counts bytes.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        LIVE.fetch_add(layout.size(), Relaxed);
        // SAFETY: same contract as the caller's.
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        LIVE.fetch_sub(layout.size(), Relaxed);
        // SAFETY: same contract as the caller's.
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static GLOBAL: Counting = Counting;

/// Bytes per key that the container built by `build` holds live, not counting
/// the `key_bytes` of key payload.
fn overhead<T>(n: usize, key_bytes: usize, build: impl FnOnce() -> T) -> f64 {
    let before = LIVE.load(Relaxed);
    let container = build();
    let used = LIVE.load(Relaxed) - before;
    drop(container);
    (used as f64 - key_bytes as f64) / n as f64
}

fn report(label: &str, keys: &[Vec<u8>]) {
    let n = keys.len();
    let key_bytes: usize = keys.iter().map(Vec::len).sum();
    // Both are filled one key at a time. (`collect()` would let `BTreeSet`
    // sort the input and bulk-build perfectly packed nodes, which says
    // nothing about a set that is built up by inserts.)
    let fb = overhead(n, key_bytes, || {
        let mut s = FbTreeSet::new();
        for k in keys {
            s.insert(k);
        }
        s
    });
    let bt = overhead(n, key_bytes, || {
        let mut s: BTreeSet<Box<[u8]>> = BTreeSet::new();
        for k in keys {
            s.insert(k.as_slice().into());
        }
        s
    });
    println!(
        "  {label:<34} {fb:>8.1} {bt:>20.1}   {:>4.0}%",
        100.0 * (1.0 - fb / bt)
    );
}

fn main() {
    let n = 1_000_000usize;
    let mut state = 1u64;
    let mut next = move || {
        state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    };
    println!("overhead per key in bytes ({n} keys), excluding the key bytes");
    println!(
        "  {:<34} {:>8} {:>20}   {:>5}",
        "", "fbtree", "BTreeSet<Box<[u8]>>", "saved"
    );
    let seq: Vec<Vec<u8>> = (0..n).map(|i| format!("member:{i:013}").into_bytes()).collect();
    report("20-byte keys, inserted ascending", &seq);
    let mut shuffled = seq.clone();
    for i in (1..n).rev() {
        shuffled.swap(i, (next() % (i as u64 + 1)) as usize);
    }
    report("20-byte keys, inserted randomly", &shuffled);
    let small: Vec<Vec<u8>> = (0..n).map(|_| next().to_be_bytes().to_vec()).collect();
    report("8-byte keys, inserted randomly", &small);

    // For reference, the best case of `BTreeSet`: `collect()` sorts the input
    // and bulk-builds fully packed nodes. fbtree has no bulk loader, so there
    // is nothing to compare this with.
    let key_bytes: usize = seq.iter().map(Vec::len).sum();
    let bulk = overhead(n, key_bytes, || {
        seq.iter()
            .map(|k| Box::<[u8]>::from(k.as_slice()))
            .collect::<BTreeSet<_>>()
    });
    println!(
        "  {:<34} {:>8} {bulk:>20.1}",
        "20-byte keys, bulk-built (collect)", "n/a"
    );
}
