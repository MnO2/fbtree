# feature-btree

[![CI](https://github.com/MnO2/fbtree/actions/workflows/ci.yml/badge.svg)](https://github.com/MnO2/fbtree/actions/workflows/ci.yml)
[![crates.io](https://img.shields.io/crates/v/feature-btree.svg)](https://crates.io/crates/feature-btree)
[![docs.rs](https://img.shields.io/docsrs/feature-btree)](https://docs.rs/feature-btree)
[![License: MIT OR Apache-2.0](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue.svg)](#license)
[![MSRV: 1.77](https://img.shields.io/badge/rustc-1.77%2B-orange.svg)](Cargo.toml)

A **Feature B+ tree** (*fbtree* for short) in Rust: an in-memory ordered map
(`FbTreeMap<V>`) and set (`FbTreeSet`) keyed by byte strings, with `O(log n)`
rank queries.

* **Fast on byte-string keys.** Inserts, lookups and removals run at 1.4× to
  5.0× the speed of `std::collections::BTreeMap<Box<[u8]>, _>` at 5 million
  keys, with half the memory overhead for sequentially inserted keys. See
  [Performance](#performance) for the full picture, including where it loses.
* **Order statistics built in.** `rank`, `get_by_rank` and `range_by_rank` are
  tree descents, not scans.
* **Small and self-contained.** `no_std` + `alloc`, no dependencies (not even
  dev-dependencies), no SIMD intrinsics, no platform-specific code.
* **Checked against a proved model.** A Lean 4 model of the algorithms with
  machine-checked proofs lives in [`lean/`](lean), and the test suite requires
  the Rust code to behave exactly like it.
  **Read [Verification](#verification) for what that does and does not cover.**

It is single-threaded: a plain owned container, like `BTreeMap`.

```rust
use feature_btree::FbTreeMap;

let mut m = FbTreeMap::new();
m.insert(b"carol", 3);
m.insert(b"alice", 1);
m.insert(b"bob", 2);

assert_eq!(m.get(b"bob"), Some(&2));
assert_eq!(m.rank(b"bob"), Ok(1));                        // 1 key is smaller
assert_eq!(m.get_by_rank(2), Some((&b"carol"[..], &3)));  // third smallest
assert_eq!(m.range("b"..).count(), 2);
assert_eq!(m.pop_first().unwrap().1, 1);
```

## Contents

* [Background](#background)
* [Installation](#installation)
* [API](#api)
* [Design](#design)
* [Performance](#performance)
* [Verification](#verification)
* [Limitations](#limitations)
* [Repository layout](#repository-layout)
* [Building and testing](#building-and-testing)
* [License](#license)

## Background

The design follows the FB+-tree of Chen, Li, Li and Deng, *FB+-tree: A
Memory-Optimized B+-tree with Latch-Free Update* (2025,
[arXiv:2503.23397](https://arxiv.org/abs/2503.23397)): a B+ tree whose nodes
keep a small fixed-size *feature* of every key, so that a search inside a node
compares integers that sit next to each other instead of chasing a pointer per
key. This crate implements the data structure only, without the paper's
latch-free concurrency protocol.

Valkey 9.2 replaces the skiplist behind large sorted sets with a structure of
the same family, which it also calls *fbtree*
([blog post](https://valkey.io/blog/from-skiplist-to-b+tree/)). This crate is an
independent implementation of the idea, not a port of that code.

## Installation

```sh
cargo add feature-btree
```

or in `Cargo.toml`:

```toml
[dependencies]
feature-btree = "0.2"
```

It needs Rust 1.77 or later and `alloc`; it does not need `std`.
[CHANGELOG.md](CHANGELOG.md) lists what changed between versions.

The crate is published as `feature-btree` (imported as `feature_btree`) because
the short name was already taken on crates.io. The repository keeps the short
name.

## API

`FbTreeMap<V>`:

| | |
|---|---|
| Point access | `insert`, `get`, `get_mut`, `get_key_value`, `contains_key`, `remove`, `remove_entry` |
| Ends | `first_key_value`, `last_key_value`, `pop_first`, `pop_last` |
| Order statistics | `rank`, `get_by_rank`, `range_by_rank` |
| Iteration | `iter`, `iter_mut`, `keys`, `values`, `values_mut`, `range`, `range_mut`, `into_iter` |
| Other | `len`, `is_empty`, `clear`, `height` |
| Traits | `Clone`, `Debug`, `Default`, `PartialEq`, `Eq`, `Extend`, `FromIterator`, `IntoIterator`, `Send`/`Sync` when `V` is |

All iterators are double-ended and exact-size. `FbTreeSet` offers the same
without values.

Things to know:

* Keys are ordered like `<[u8] as Ord>`: by unsigned byte, with a proper prefix
  sorting before its extensions. Encode integers big-endian to get numeric
  order.
* Keys are copied into the tree on insert and may be at most `u32::MAX` bytes
  long. `remove_entry`, `pop_first` and `pop_last` hand the key back as
  `Box<[u8]>`.
* `range` takes bounds of any type that is `AsRef<[u8]>`, such as `m.range("b"..)`.
  With a byte-string literal, which is an array, the compiler cannot tell which
  type is meant; make it a slice: `m.range(&b"b"[..]..)`.
* `rank(key)` returns `Ok(r)` if the key is present and `Err(r)` if not, where
  `r` is the number of smaller keys, in the manner of `slice::binary_search`.

Two runnable examples show the rank queries at work:

```sh
cargo run --example leaderboard   # a sorted-set style leaderboard
cargo run --example prefix_scan   # prefix scans, O(log n) prefix counts, pagination
```

## Design

| | |
|---|---|
| Fanout | 60 keys per node. A leaf is exactly 768 bytes, an inner node 1712 bytes (64-bit). |
| Entries | One allocation per entry: `[value][len: u32][key bytes]`. Leaves hold pointers to entries. |
| Anchors | Inner nodes do not copy separator keys; they point at the greatest entry of each child. |
| Features | Each node stores the length of a prefix common to its keys and, per key, the 4 bytes after that prefix as a big-endian `u32`. A lookup compares the probe's feature against all lanes at once (a fixed 64-lane loop that LLVM vectorises) and dereferences key bytes only for the keys whose feature ties. |
| Prefix | The last 8 bytes of the common prefix are kept inline, and each level passes a hint to the next about how many probe bytes are already verified, so checking a node's prefix usually costs no pointer chase. |
| Rank | Inner nodes store subtree sizes. |
| Leaves | Doubly linked, for scans in both directions. |
| Fast paths | Ascending inserts skip the search (one comparison with the current maximum) and fill nodes to 100%; `pop_first`/`pop_last` descend without comparing keys. |
| Deletion | An emptied node is freed; a node below half full merges with a sibling if the result is at most 7/8 full. |

[docs/design.md](docs/design.md) walks through the layout and every algorithm,
with a worked example of the feature search.

## Performance

Apple M4 Pro, Rust 1.97, macOS system allocator, single thread. Nanoseconds per
operation; "×" is `BTreeMap<Box<[u8]>, u64>` time divided by fbtree time, so a
value above 1 means fbtree is faster. Every number is the median of three runs.

5,000,000 keys:

| | random `u64` | ascending `u64` | `user:profile:<12 digits>` | URL-like, 41 B |
|---|---|---|---|---|
| insert | 220 ns (2.4×) | 27.5 ns (4.4×) | 351 ns (2.0×) | 512 ns (1.4×) |
| get, hit | 280 ns (2.8×) | 208 ns (3.4×) | 298 ns (2.7×) | 487 ns (1.8×) |
| get, miss | 237 ns (2.8×) | 116 ns (5.0×) | 241 ns (3.0×) | 448 ns (1.7×) |
| remove | 383 ns (1.7×) | 361 ns (1.9×) | 394 ns (1.9×) | 571 ns (1.5×) |
| pop_first + push max | 128 ns (1.6×) | 79.6 ns (1.9×) | 115 ns (1.6×) | 124 ns (1.6×) |
| scan 100 after a seek, per key | 11.2 ns (1.9×) | 7.3 ns (1.6×) | 12.1 ns (1.8×) | 14.5 ns (1.5×) |
| iterate all, per key | 8.4 ns (2.0×) | 1.5 ns (2.0×) | 8.8 ns (1.9×) | 8.7 ns (1.9×) |
| rank | 303 ns | 272 ns | 319 ns | 547 ns |
| get_by_rank | 162 ns | 161 ns | 169 ns | 167 ns |

How this changes with size, and where it does not hold:

* At 1,000,000 keys the ratios range from 1.2× to 4.2×.
* At 100,000 keys they range from 1.4× to 4.0× on the first three key sets.
  On the URL-like keys `BTreeMap` is level or up to 10% **faster** on insert,
  lookup and remove (0.90× to 0.99×); see the weak spot below.
* The scan rows are a few nanoseconds per key and depend on heap layout as much
  as on the data structure. Full iteration over sequentially inserted keys in
  particular came out anywhere between 0.7× and 3.6× in different process
  states and is best read as a tie.
* Timings moved by about 10% between runs in the median, and by much more in
  individual cells. Differences below 20% are not results.

Memory overhead per key beyond the key bytes, 1,000,000 keys (bytes requested
from the allocator):

| | fbtree | `BTreeSet<Box<[u8]>>` |
|---|---|---|
| inserted ascending | 17.3 B | 34.3 B |
| inserted in random order | 23.3 B | 27.1 B |
| bulk-built with `collect()` from sorted input | n/a | 18.2 B |

This crate has no bulk loader, so the last row has no counterpart.

[docs/benchmarks.md](docs/benchmarks.md) has the methodology, the full tables
for all three sizes with absolute numbers for both containers, the run-to-run
variation, and the raw output. Reproduce with:

```sh
cargo bench --bench throughput -- 5000000
cargo bench --bench memory
```

### Known weak spot

Keys with a constant infix after a short varying field, such as
`…/123/item-456789`, make the 4-byte features of many anchors in an inner node
identical (`3/it`, `3/it`, …). Ties are resolved by binary search on the real
keys, costing several cache misses. That is why the URL-like column is the
slowest, and why `BTreeMap` catches up on it when the map is small. It is
inherent to prefix-plus-4-bytes features; wider features in inner nodes would
mitigate it and are not implemented.

## Verification

There are three layers. Only the first is proof.

### 1. Proved in Lean (about a model)

`lean/FbTree/` is a functional model of the algorithms, 2,700 lines, with no
`sorry`. `lake env lean Audit.lean` prints the axioms each main theorem depends
on and fails if one of them is not among Lean's three standard axioms.
[`lean/README.md`](lean/README.md) maps the files.

*Feature search* (`Search.lean`, a line-by-line model of `search` and
`child_hint` in `src/node.rs`):

* `search_spec`: given the node invariant (sorted keys, all starting with the
  node prefix, lane `i` holding the feature of key `i`, unused lanes padded) and
  a valid hint, the search returns exactly the number of keys below the probe,
  its equality flag is exact, and it reports exactly whether the probe carries
  the prefix. This covers the zero-padding of short keys and the clamping of the
  padded lanes.
* `childHint_valid`, `hint_valid_for_child`: the hint passed to the child is
  sound.
* `isPrefix_of_between`, `shrink_prefix_valid`: the two facts the prefix
  maintenance relies on (a key between two keys sharing a prefix shares it;
  shrinking to the common prefix length is valid).
* `xor_clz_eq_lcp`: the `leading_zeros(f ^ g) / 8` trick counts equal leading
  bytes. Proved with `bv_decide`, so this one theorem additionally trusts the
  Lean compiler; the axiom audit makes an exception for it.

*Tree* (`Tree.lean`, `Theorems.lean`; a model of `src/map.rs` that makes the
same routing, split, merge and root-collapse decisions):

* `Model.run_spec`: after any sequence of inserts and deletes starting from
  the empty tree, the tree holds exactly the keys a sorted list would hold, and
  the invariant holds: bounded node sizes, strictly sorted keys, exact anchors,
  exact subtree sizes, no empty children.
* `Model.member_iff`, `Model.rank_eq`, `Model.get?_eq`: lookup, rank and
  select answer according to that sorted list.

### 2. Tested: Rust against the Lean model

The model is executable (`lean/Main.lean`). `tests/conformance.rs` replays
traces on both sides and requires identical output:

* whole-tree traces: every answer of insert / delete / lookup / rank / select /
  pop, plus the exact **shape** of the tree (which keys are in which node at
  every level). That is 21 random traces and about 190,000 compared outputs at
  fanout 60, and again about 100,000 at fanout 4, where splits and merges happen
  constantly. One more trace inserts sequential keys and pops them at both ends
  of the tree, where nodes are split differently;
* the node search in isolation: every field of the search result and every
  hint, on 6,000 random nodes per fanout.

### 3. Tested: Rust on its own

* Differential tests against `std::collections::BTreeMap` and `BTreeSet` over
  seven key distributions, with `check_invariants()` after every mutation. That
  function checks the hypotheses of the Lean theorems on the real data
  structure, plus the leaf chain. All iterators, the mutable ones included, are
  consumed from both ends and with every kind of range bound.
* Costs that can be counted, so that a change that only makes the tree slower
  does not go unnoticed: how many keys a search reads, how full the nodes are
  after inserts and removals, how often churn at the front splits a node, and
  that every allocation is an entry or a node of the tree.
* Mutation tests: each of several hundred deliberate mistakes in the code has to
  make a test fail, see [Building and testing](#building-and-testing).
* Miri (Stacked Borrows with strict provenance at both fanouts, Tree Borrows at
  the default fanout): no undefined behaviour and no leaks in the unsafe code on
  the tested paths.

### What is *not* verified

* **The Rust code is not proved correct.** Nothing mechanically connects
  `src/*.rs` to the Lean model; the connection is layer 2, which is testing.
  (A tool such as Aeneas could translate safe Rust to Lean, but this crate is
  raw-pointer code for performance.) Memory safety rests on Miri and review.
* How the Rust code *maintains* `prefix_len`, the features and the inline
  prefix tail is not modelled: the model recomputes them from the keys. Their
  consistency is checked at run time by `check_invariants()` only.
* The model is a set of keys. Values, iterators and ranges, the leaf chain,
  `Clone`, `Drop` and `IntoIterator` are only tested. `pop_first`/`pop_last` are
  compared against the model's delete of the minimum / maximum.
* No bounds on height or space usage are proved.

## Limitations

* Single-threaded (the FB+-tree paper's latch-free protocol is not
  implemented). `Send`/`Sync` follow the usual rules for owned containers.
* No bulk loading, no range deletion, no entry API, no `retain`.
* Deletion does not maintain the textbook "every node at least half full": a
  node below half full merges only when a sibling has room at that moment, and
  the height only shrinks when the root is left with a single child. Removals in
  an unfavourable pattern can leave the leaves about a quarter full.
* The node layout is tuned for 64-bit targets. There are no SIMD intrinsics:
  the feature comparison relies on LLVM auto-vectorisation, which was confirmed
  by inspecting the aarch64 binary (NEON `cmhi`/`cmhs`). All published numbers
  are from `aarch64-apple-darwin`; CI also runs the tests on x86-64 Linux.
* `check_invariants`, `debug_shape`, `search_probe` and the compiler flag
  `--cfg fbtree_tiny_nodes` exist for the test suite. They are hidden from the
  documentation and are not part of the supported API.

## Repository layout

```text
src/
  lib.rs          crate documentation and exports
  node.rs         entry and node layout, feature search, prefix maintenance
  map.rs          FbTreeMap: descent, split, merge, rank
  iter.rs         iterators over the leaf chain
  set.rs          FbTreeSet, a wrapper around FbTreeMap<()>
  debug.rs        check_invariants and the hooks used by the tests
tests/
  model.rs        differential tests against std's BTreeMap
  cost.rs         allocations and nodes, counted
  conformance.rs  Rust against the executable Lean model
  common/         deterministic RNG, key generators and a counting allocator
benches/
  throughput.rs   ns/op against BTreeMap
  memory.rs       bytes/key against BTreeSet
  results/        raw output behind the published numbers
examples/
  leaderboard.rs  sorted-set style leaderboard
  prefix_scan.rs  prefix scans and prefix counts
docs/
  design.md       how the data structure works
  benchmarks.md   methodology and full results
lean/             Lean 4 model, proofs and executable model (see lean/README.md)
scripts/
  verify.py       runs all checks; CI runs the same script
  mutants.py      the mutation tests
```

## Building and testing

```sh
cargo test             # unit, differential and doc tests
scripts/verify.py      # everything
scripts/verify.py test # one group of checks
```

`cargo test` needs nothing but Rust. It reports the comparison with the Lean
model as ignored, because that needs the model.

`scripts/verify.py` runs all the checks there are, and
[CI](.github/workflows/ci.yml) runs the same script on every push:

| Group | Check |
|---|---|
| `test` | rustfmt |
| `test` | Clippy at fanout 60 |
| `test` | Clippy at fanout 4 |
| `test` | tests at fanout 60, with debug assertions |
| `test` | tests at fanout 4, with debug assertions |
| `test` | tests at fanout 60, release build |
| `test` | examples run |
| `test` | documentation builds without warnings |
| `test` | the README and CI match this list |
| `msrv` | the library builds with Rust 1.77 |
| `lean` | Lean proofs, no `sorry` |
| `lean` | axioms behind the main theorems |
| `lean` | Rust against the Lean model, fanout 60 |
| `lean` | Rust against the Lean model, fanout 4 |
| `miri` | Miri, Stacked Borrows, fanout 60 |
| `miri` | Miri, Stacked Borrows, fanout 4 |
| `miri` | Miri, Tree Borrows, fanout 60 |
| `mutants` | tests notice deliberate mistakes in the code |

A missing tool, a check that finds nothing to look at and a test that nothing
runs are all failures; nothing is skipped silently. The script needs Python 3.8,
Rust 1.77 and a nightly toolchain with Miri next to the stable one, and
[elan](https://github.com/leanprover/elan) for Lean 4.36.0, which is pinned in
`lean/lean-toolchain`.

The last group, `mutants`, tests the tests. It makes several hundred small
changes to the code, one at a time: it leaves out a statement, inverts a
condition or lets a function abort when it is called. For each of them some test
has to fail. The few exceptions are listed in `scripts/mutants-expected.txt`, with
the reason why each of them is harmless.

"Fanout 4" is a build with `RUSTFLAGS="--cfg fbtree_tiny_nodes"`, where nodes hold
4 keys instead of 60, so that short tests split and merge nodes at every level.

The benchmarks are separate:

```sh
cargo bench --bench throughput -- 5000000
cargo bench --bench memory
```

## License

Licensed under either of

* Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE))
* MIT license ([LICENSE-MIT](LICENSE-MIT))

at your option.

Unless you explicitly state otherwise, any contribution intentionally submitted
for inclusion in this work by you, as defined in the Apache-2.0 license, shall
be dual licensed as above, without any additional terms or conditions.
