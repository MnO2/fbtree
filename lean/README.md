# Lean model and proofs

A Lean 4 development about the algorithms of the `feature-btree` crate. It contains

* a purely functional **model** of the tree and of the per-node feature
  search,
* machine-checked **proofs** that the model is correct with respect to a
  sorted list of keys, and
* an **executable** version of the model, which the Rust test suite runs side
  by side with the Rust implementation.

The proofs are about the model. Nothing here mechanically connects the model
to the Rust source; that connection is made by testing. The top-level
[README](../README.md#verification) spells out what is and is not covered.

No `sorry`, no custom axioms, no dependencies beyond Lean's standard library.

## Building

The toolchain is pinned in [`lean-toolchain`](lean-toolchain) (Lean 4.36.0);
[elan](https://github.com/leanprover/elan) picks it up automatically.

```sh
lake build                  # checks every proof and builds the `model` executable
lake env lean Audit.lean    # checks the axioms each main theorem depends on
```

`Audit.lean` prints the axioms and fails if a theorem depends on anything but
`propext`, `Classical.choice` and `Quot.sound`. The one exception it makes is for
`xor_clz_eq_lcp`. That theorem is proved by `bv_decide`, a SAT-based tactic whose
certificate is checked by compiled code, so it additionally trusts the Lean
compiler.

## Layout

Files are listed in dependency order.

| File | Contents |
|---|---|
| [`FbTree/Order.lean`](FbTree/Order.lean) | The specification: strictly sorted lists with lower bound `lb`, insertion `ins` and deletion `del`, and how each distributes over `a ++ b`. |
| [`FbTree/Bytes.lean`](FbTree/Bytes.lean) | Byte strings ordered like Rust's `<[u8] as Ord>`; proof that this is a strict total order; the prefix lemmas (`isPrefix_of_between`, `shrink_prefix_valid`). |
| [`FbTree/Search.lean`](FbTree/Search.lean) | Model of `search` and `child_hint` from `src/node.rs`, with `search_spec`, `childHint_valid` and `hint_valid_for_child`. |
| [`FbTree/Bits.lean`](FbTree/Bits.lean) | `xor_clz_eq_lcp`: the `leading_zeros(f ^ g) / 8` trick counts equal leading bytes. |
| [`FbTree/Tree.lean`](FbTree/Tree.lean) | Model of the tree in `src/map.rs`: `insert`, `delete`, `member`, `rank`, `get?`, with the same split, merge and root-collapse decisions as the Rust code. |
| [`FbTree/Basic.lean`](FbTree/Basic.lean) | The invariant `WF` and the routing lemmas (the lower bound among the anchors identifies the one child that can hold a key). |
| [`FbTree/Lookup.lean`](FbTree/Lookup.lean) | `member`, `rank` and `get?` are correct on a well-formed tree. |
| [`FbTree/Insert.lean`](FbTree/Insert.lean) | `insert` preserves the invariant and acts as `ins` on the key list. |
| [`FbTree/Delete.lean`](FbTree/Delete.lean) | `delete` preserves the invariant and acts as `del` on the key list. |
| [`FbTree/Theorems.lean`](FbTree/Theorems.lean) | The statements for whole trees, ending in `Model.run_spec`. |
| [`FbTree.lean`](FbTree.lean) | Library root; imports everything above. |
| [`Main.lean`](Main.lean) | The executable model: reads a trace of operations, prints the answers and tree shapes. |
| [`Audit.lean`](Audit.lean) | Instantiates the main theorem at the Rust crate's fanout and checks axiom dependencies. |

## Main results

**The tree.** For any sequence of inserts and deletes applied to the empty
tree, with any valid parameters (in particular fanout 60):

* `Model.run_spec`: the keys of the resulting tree are exactly those of a
  sorted list that underwent the same operations, and the invariant `Model.WF`
  holds: bounded node sizes, strictly sorted keys, exact anchors, exact subtree
  sizes, no empty children.
* `Model.member_iff`, `Model.rank_eq`, `Model.get?_eq`: lookup, rank and
  select on a well-formed tree answer according to that sorted list.

**The feature search.** For a node whose keys are sorted and share the node
prefix, whose lanes hold the features of its keys, and a valid hint:

* `search_spec`: the search returns exactly the number of keys below the
  probe, its equality flag is exact, and it reports exactly whether the probe
  carries the prefix.
* `childHint_valid`, `hint_valid_for_child`: the hint handed to the child is
  sound.

## What the model leaves out

* **Values.** The model is a set of keys.
* **Memory.** There are no pointers, allocations or leaf links in the model.
* **Metadata maintenance.** The model of the tree computes lower bounds
  directly; the model of the search takes a node whose prefix and features are
  already consistent. How the Rust code keeps `prefix_len`, the features and
  the inline prefix tail up to date across updates is not modelled.
* **Iterators and ranges**, `Clone`, `Drop`.

## The executable model and the conformance tests

`lake build` produces `.lake/build/bin/model`. It reads one operation per line
on standard input and prints one line of output per operation; the trace
format is documented at the top of [`Main.lean`](Main.lean). The functions it
runs are the definitions the theorems above are about.

[`tests/conformance.rs`](../tests/conformance.rs) generates traces, replays
them on the Rust tree and on this model, and requires identical
output: every answer, and the exact shape of the tree (which keys sit in which
node at every level). From the repository root:

```sh
FBTREE_REQUIRE_LEAN=1 cargo test --release --test conformance
FBTREE_REQUIRE_LEAN=1 RUSTFLAGS="--cfg fbtree_tiny_nodes" cargo test --release --test conformance
```

Without `FBTREE_REQUIRE_LEAN` the tests skip themselves when the model binary
has not been built.
