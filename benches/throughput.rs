//! Throughput benchmark: `FbTreeMap<u64>` against
//! `std::collections::BTreeMap<Box<[u8]>, u64>` on four key distributions.
//!
//! ```text
//! cargo bench --bench throughput               # 1,000,000 keys
//! cargo bench --bench throughput -- 5000000    # any other key count
//! ```
//!
//! Timings are wall-clock nanoseconds per operation, best of three runs. The
//! harness is hand-rolled (`harness = false`) so that the crate keeps zero
//! dependencies, dev-dependencies included. `docs/benchmarks.md` explains how
//! each row is measured and records the published results.

use feature_btree::FbTreeMap;
use std::collections::BTreeMap;
use std::hint::black_box;
use std::ops::Bound;
use std::time::Instant;

/// The baseline: the standard library's B-tree with owned byte-string keys.
type Baseline = BTreeMap<Box<[u8]>, u64>;

/// splitmix64: deterministic, so every run benchmarks the same keys.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
}

/// Fisher-Yates shuffle.
fn shuffle<T>(v: &mut [T], rng: &mut Rng) {
    for i in (1..v.len()).rev() {
        v.swap(i, (rng.next() % (i as u64 + 1)) as usize);
    }
}

/// Best-of-three timing of `run`, in ns per `n` operations.
///
/// `setup` produces the input of each run. Only `run` is timed: neither the
/// setup nor dropping what `run` returns counts. A measurement that consumes
/// a container therefore gets a fresh one each time, and returning the
/// container from `run` keeps its deallocation out of the timing.
fn time_with<S, R>(n: usize, mut setup: impl FnMut() -> S, mut run: impl FnMut(S) -> R) -> f64 {
    let mut best = f64::INFINITY;
    for _ in 0..3 {
        let input = setup();
        let t = Instant::now();
        let out = black_box(run(black_box(input)));
        let elapsed = t.elapsed();
        drop(out);
        best = best.min(elapsed.as_nanos() as f64 / n as f64);
    }
    best
}

/// [`time_with`] for measurements that need no per-run input.
fn time<R>(n: usize, mut run: impl FnMut() -> R) -> f64 {
    time_with(n, || (), |()| run())
}

/// Builds the fbtree map by inserting `keys` in the order given.
fn build_fb(keys: &[Vec<u8>]) -> FbTreeMap<u64> {
    let mut m = FbTreeMap::new();
    for (i, k) in keys.iter().enumerate() {
        m.insert(k, i as u64);
    }
    m
}

/// Builds the baseline map by inserting `keys` in the order given.
fn build_bt(keys: &[Vec<u8>]) -> Baseline {
    let mut m = Baseline::new();
    for (i, k) in keys.iter().enumerate() {
        m.insert(k.as_slice().into(), i as u64);
    }
    m
}

/// Prints one result row; the ratio is `BTreeMap` time over fbtree time, so
/// values above 1 mean fbtree is faster.
fn row(name: &str, fb: f64, bt: f64) {
    println!("  {name:<28} {fb:>9.1} {bt:>9.1}   {:>5.2}x", bt / fb);
}

/// Runs every measurement on one key set. `keys` are distinct and are
/// inserted in the order given; `sorted_input` only selects the row label.
fn bench(label: &str, keys: &[Vec<u8>], sorted_input: bool) {
    let n = keys.len();
    let mut rng = Rng(99);
    println!(
        "\n{label}: {n} keys, avg {} bytes",
        keys.iter().map(Vec::len).sum::<usize>() / n
    );
    println!(
        "  {:<28} {:>9} {:>9}   {:>6}",
        "ns/op", "fbtree", "BTreeMap", "ratio"
    );

    // -- insert -------------------------------------------------------
    // Build from empty, one key at a time. The finished map is returned, so
    // freeing it is not part of the measurement.
    let fb = time(n, || build_fb(keys));
    let bt = time(n, || build_bt(keys));
    row(
        if sorted_input {
            "insert (ascending)"
        } else {
            "insert (random order)"
        },
        fb,
        bt,
    );

    // The maps every read-only measurement below runs on.
    let m = build_fb(keys);
    let b = build_bt(keys);

    // -- point lookups ------------------------------------------------
    // Every key once, in shuffled order.
    let mut probes: Vec<&[u8]> = keys.iter().map(|k| &k[..]).collect();
    shuffle(&mut probes, &mut rng);
    let fb = time(n, || {
        probes
            .iter()
            .map(|k| *m.get(k).unwrap())
            .fold(0u64, u64::wrapping_add)
    });
    let bt = time(n, || {
        probes
            .iter()
            .map(|k| *b.get(*k).unwrap())
            .fold(0u64, u64::wrapping_add)
    });
    row("get (hit, random)", fb, bt);

    // Absent keys: every present key with one byte appended. Such a probe
    // shares a whole stored key as its prefix, so no comparison can stop
    // early.
    let misses: Vec<Vec<u8>> = probes
        .iter()
        .map(|k| {
            let mut k = k.to_vec();
            k.push(0x7f);
            k
        })
        .collect();
    let fb = time(n, || misses.iter().filter(|k| m.contains_key(k)).count());
    let bt = time(n, || misses.iter().filter(|k| b.contains_key(&k[..])).count());
    row("get (miss, random)", fb, bt);

    // -- order statistics (BTreeMap has none; compare with nothing) ----
    let fb = time(n, || {
        probes
            .iter()
            .map(|k| m.rank(k).unwrap())
            .fold(0usize, usize::wrapping_add)
    });
    println!("  {:<28} {fb:>9.1} {:>9}", "rank (random)", "n/a");
    let ranks: Vec<usize> = (0..n).map(|_| (rng.next() % n as u64) as usize).collect();
    let fb = time(n, || {
        ranks
            .iter()
            .map(|&r| *m.get_by_rank(r).unwrap().1)
            .fold(0u64, u64::wrapping_add)
    });
    println!("  {:<28} {fb:>9.1} {:>9}", "get_by_rank (random)", "n/a");

    // -- scans --------------------------------------------------------
    // Per key visited.
    let fb = time(n, || {
        m.iter()
            .map(|(k, v)| k.len() as u64 + *v)
            .fold(0u64, u64::wrapping_add)
    });
    let bt = time(n, || {
        b.iter()
            .map(|(k, v)| k.len() as u64 + *v)
            .fold(0u64, u64::wrapping_add)
    });
    row("iterate all", fb, bt);

    // Seek to a random present key, read 100 entries; per entry read, so the
    // seek is amortised over 100 entries.
    let scans = n / 100;
    let fb = time(scans * 100, || {
        let mut acc = 0u64;
        for k in &probes[..scans] {
            acc = m
                .range(*k..)
                .take(100)
                .map(|(_, v)| *v)
                .fold(acc, u64::wrapping_add);
        }
        acc
    });
    let bt = time(scans * 100, || {
        let mut acc = 0u64;
        for k in &probes[..scans] {
            acc = b
                .range::<[u8], _>((Bound::Included(*k), Bound::Unbounded))
                .take(100)
                .map(|(_, v)| *v)
                .fold(acc, u64::wrapping_add);
        }
        acc
    });
    row("range scan (100 per seek)", fb, bt);

    // The read-only maps are no longer needed; free them before the
    // measurements below build their own.
    drop((m, b));

    // -- remove -------------------------------------------------------
    // Every key, in shuffled order, from a map freshly built by inserts
    // (outside the timed region). The emptied map is returned.
    let fb = time_with(
        n,
        || build_fb(keys),
        |mut m| {
            for k in &probes {
                m.remove(k);
            }
            m
        },
    );
    let bt = time_with(
        n,
        || build_bt(keys),
        |mut b| {
            for k in &probes {
                b.remove(*k);
            }
            b
        },
    );
    row("remove (random order)", fb, bt);

    // -- queue pattern: pop the minimum, push a new maximum -----------
    // `n` rounds on a freshly built map, so the size stays at `n` while the
    // whole original content is replaced.
    let fb = time_with(
        n,
        || build_fb(keys),
        |mut m| {
            for i in 0..n as u64 {
                let (_, v) = m.pop_first().unwrap();
                let mut k = [0xffu8; 12];
                k[4..].copy_from_slice(&i.to_be_bytes());
                m.insert(&k, v);
            }
            m
        },
    );
    let bt = time_with(
        n,
        || build_bt(keys),
        |mut b| {
            for i in 0..n as u64 {
                let (_, v) = b.pop_first().unwrap();
                let mut k = [0xffu8; 12];
                k[4..].copy_from_slice(&i.to_be_bytes());
                b.insert(k.as_slice().into(), v);
            }
            b
        },
    );
    row("pop_first + push max", fb, bt);
}

fn main() {
    // The first numeric argument is the key count. `cargo bench` also passes
    // `--bench`, which is skipped here.
    let n: usize = std::env::args()
        .skip(1)
        .find_map(|s| s.parse().ok())
        .unwrap_or(1_000_000);
    assert!(n >= 100, "need at least 100 keys");
    let mut rng = Rng(1);

    let random: Vec<Vec<u8>> = (0..n).map(|_| rng.next().to_be_bytes().to_vec()).collect();
    bench("random u64 (8 bytes)", &random, false);

    let seq: Vec<Vec<u8>> = (0..n as u64).map(|i| i.to_be_bytes().to_vec()).collect();
    bench("sequential u64, inserted ascending", &seq, true);

    let mut users: Vec<Vec<u8>> = (0..n)
        .map(|_| format!("user:profile:{:012}", rng.next() % (n as u64 * 50)).into_bytes())
        .collect();
    users.sort();
    users.dedup();
    shuffle(&mut users, &mut rng);
    bench(
        "\"user:profile:<12 digits>\" (25 bytes, shared prefix)",
        &users,
        false,
    );

    let mut urls: Vec<Vec<u8>> = (0..n)
        .map(|_| {
            format!(
                "https://example.com/{}/{}/item-{}",
                ["api", "static", "docs", "blog"][(rng.next() % 4) as usize],
                rng.next() % 500,
                rng.next() % (n as u64 * 4)
            )
            .into_bytes()
        })
        .collect();
    urls.sort();
    urls.dedup();
    shuffle(&mut urls, &mut rng);
    bench("URL-like (hierarchical, variable length)", &urls, false);
}
