//! # feature-btree
//!
//! A **Feature B+ tree**: an in-memory ordered map ([`FbTreeMap`]) and set
//! ([`FbTreeSet`]) keyed by byte strings, with `O(log n)` rank queries.
//!
//! ```
//! use feature_btree::FbTreeMap;
//!
//! let mut m = FbTreeMap::new();
//! m.insert(b"carol", 3);
//! m.insert(b"alice", 1);
//! m.insert(b"bob", 2);
//!
//! assert_eq!(m.get(b"bob"), Some(&2));
//! assert_eq!(m.rank(b"bob"), Ok(1)); // one key is smaller
//! assert_eq!(m.get_by_rank(2), Some((&b"carol"[..], &3))); // third smallest
//! assert_eq!(m.range("b"..).count(), 2);
//! assert_eq!(m.pop_first().unwrap().1, 1);
//! ```
//!
//! ## Design
//!
//! The design follows the FB+-tree of Chen et al. (*FB+-tree: A
//! Memory-Optimized B+-tree with Latch-Free Update*, 2025,
//! [arXiv:2503.23397](https://arxiv.org/abs/2503.23397)), without that paper's
//! concurrency protocol:
//!
//! * **High fanout.** Nodes hold up to 60 keys, so a tree with 100 million
//!   keys is 5 levels deep.
//! * **Feature comparison.** Every node records the length of a prefix shared
//!   by all of its keys and, per key, a 4-byte *feature*: the bytes right
//!   after that prefix. A probe is located by comparing its own feature
//!   against all features of the node in one fixed-length loop that the
//!   compiler vectorises; key bytes are dereferenced only when features tie.
//! * **Anchors are pointers.** Inner nodes do not copy separator keys. They
//!   point at the greatest entry of each child, which costs no extra memory.
//! * **Order statistics.** Inner nodes store subtree sizes, giving
//!   [`rank`](FbTreeMap::rank), [`get_by_rank`](FbTreeMap::get_by_rank) and
//!   [`range_by_rank`](FbTreeMap::range_by_rank).
//! * **Linked leaves** for fast scans in both directions, and dedicated fast
//!   paths for ascending inserts and for popping at either end.
//!
//! The crate is `no_std` (it needs `alloc`), has no dependencies and is not
//! thread-safe beyond the usual `Send`/`Sync` rules for owned containers.
//!
//! `docs/design.md` in the repository explains the layout and the algorithms
//! in detail.
//!
//! ## Keys
//!
//! Keys are byte strings, ordered like `<[u8] as Ord>`: lexicographically by
//! unsigned byte, a proper prefix sorting before its extensions. To get a
//! numeric order, encode integers big-endian. Keys are copied into the tree
//! on insert and may be at most `u32::MAX` bytes long.
//!
//! ## Verification
//!
//! The `lean/` directory contains a Lean 4 model of the algorithms with
//! machine-checked proofs, and the test suite checks the Rust implementation
//! against that model. The proofs are about the model: the Rust code itself
//! is tested against it, not proved. See the README for exactly what is and
//! is not covered.

#![no_std]
#![deny(unsafe_op_in_unsafe_fn)]
#![warn(missing_docs, missing_debug_implementations)]

extern crate alloc;

mod debug;
pub mod iter;
mod map;
mod node;
pub mod set;

pub use map::FbTreeMap;
pub use set::FbTreeSet;

// Test-suite hooks, not part of the supported API.
#[doc(hidden)]
pub use debug::{search_probe, SearchProbe};

/// Maximum number of keys per node. Exposed for the conformance tests only.
#[doc(hidden)]
pub const NODE_CAPACITY: usize = node::B;
