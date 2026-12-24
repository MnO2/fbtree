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

#[path = "../tests/common/alloc.rs"]
mod alloc;
#[path = "../tests/common/mod.rs"]
mod common;
use alloc::live;
use common::Rng;
use feature_btree::FbTreeSet;
use std::collections::BTreeSet;

/// Bytes per key that the container built by `build` holds live, not counting
/// the `key_bytes` of key payload.
fn overhead<T>(n: usize, key_bytes: usize, build: impl FnOnce() -> T) -> f64 {
    let (_, before) = live();
    let container = build();
    let used = live().1 - before;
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
    let mut rng = Rng(1);
    println!("overhead per key in bytes ({n} keys), excluding the key bytes");
    println!(
        "  {:<34} {:>8} {:>20}   {:>5}",
        "", "fbtree", "BTreeSet<Box<[u8]>>", "saved"
    );
    let seq: Vec<Vec<u8>> = (0..n).map(|i| format!("member:{i:013}").into_bytes()).collect();
    report("20-byte keys, inserted ascending", &seq);
    let mut shuffled = seq.clone();
    for i in (1..n).rev() {
        shuffled.swap(i, rng.below(i as u64 + 1) as usize);
    }
    report("20-byte keys, inserted randomly", &shuffled);
    let small: Vec<Vec<u8>> = (0..n).map(|_| rng.next().to_be_bytes().to_vec()).collect();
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
