//! Shared helpers: a tiny deterministic RNG and key generators, so the tests
//! and the benchmarks need no external crates.
#![allow(dead_code)]

use feature_btree::FbTreeMap;

pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        // splitmix64
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    pub fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// Key distributions chosen to stress different parts of the feature search.
#[derive(Clone, Copy, Debug)]
pub enum Dist {
    /// Uniformly random 8-byte keys: no shared prefix.
    Random8,
    /// Big-endian counters from a small universe: long shared prefixes,
    /// frequent hits on existing keys.
    Dense(u64),
    /// Variable length over a 3-letter alphabet including 0x00: many keys
    /// that are prefixes of each other and zero bytes that collide with the
    /// zero padding of features.
    Tiny,
    /// A long common prefix followed by a short random tail.
    Prefixed,
    /// Bytes drawn from {0x00, 0xff}: features hit both extremes, including
    /// the padding value 0xffff_ffff.
    Extremes,
    /// Hierarchical "dir/dir/file" style keys.
    Paths,
}

pub const ALL_DISTS: [Dist; 7] = [
    Dist::Random8,
    Dist::Dense(64),
    Dist::Dense(5000),
    Dist::Tiny,
    Dist::Prefixed,
    Dist::Extremes,
    Dist::Paths,
];

pub fn gen_key(rng: &mut Rng, d: Dist) -> Vec<u8> {
    match d {
        Dist::Random8 => rng.next().to_be_bytes().to_vec(),
        Dist::Dense(n) => rng.below(n).to_be_bytes().to_vec(),
        Dist::Tiny => {
            let len = rng.below(7) as usize;
            (0..len).map(|_| [0u8, 1, 0xff][rng.below(3) as usize]).collect()
        }
        Dist::Prefixed => {
            let mut k = b"tenant:0001:user:".to_vec();
            let len = 1 + rng.below(6) as usize;
            k.extend((0..len).map(|_| b'a' + rng.below(4) as u8));
            k
        }
        Dist::Extremes => {
            let len = rng.below(10) as usize;
            (0..len)
                .map(|_| if rng.below(2) == 0 { 0u8 } else { 0xff })
                .collect()
        }
        Dist::Paths => {
            let depth = 1 + rng.below(4);
            let mut k = Vec::new();
            for _ in 0..depth {
                k.extend_from_slice(format!("dir{}/", rng.below(6)).as_bytes());
            }
            k.extend_from_slice(format!("f{}", rng.below(40)).as_bytes());
            k
        }
    }
}

/// Number of leaves and of inner nodes, read off the printed shape of the tree.
pub fn count_nodes<V>(m: &FbTreeMap<V>) -> (usize, usize) {
    // The printed shape of the empty map has a pair of brackets, too.
    if m.is_empty() {
        return (0, 0);
    }
    let shape = m.debug_shape();
    (shape.matches('[').count(), shape.matches('(').count())
}
