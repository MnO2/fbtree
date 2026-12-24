# Design

This document explains how `feature-btree` works, in enough detail to read the source
with confidence. The short version is in the [README](../README.md#design); the
proofs about the algorithms are described in [`lean/README.md`](../lean/README.md).

Source map:

| File | Contents |
|---|---|
| [`src/node.rs`](../src/node.rs) | Entry and node layout, the feature search, key shifting, prefix maintenance. |
| [`src/map.rs`](../src/map.rs) | `FbTreeMap`: descent, split, merge, root growth and collapse, rank arithmetic. |
| [`src/iter.rs`](../src/iter.rs) | Iterators over the leaf chain. |
| [`src/set.rs`](../src/set.rs) | `FbTreeSet`, a thin wrapper around `FbTreeMap<()>`. |
| [`src/debug.rs`](../src/debug.rs) | `check_invariants`, `debug_shape` and the search probe used by the tests. |

## 1. The problem a feature solves

A B+ tree with a fanout of 60 over byte-string keys has a bad inner loop if it
is built naively. Keys vary in length, so a node stores pointers to them, and a
binary search over 60 keys dereferences about six of those pointers. Each
dereference is a probable cache miss, and the comparison itself is a
byte-by-byte loop over a prefix that all keys of the node usually share.

A *feature* is a fixed-size summary of a key, stored in the node itself, that
decides most comparisons without touching the key. Each node records

* `prefix_len`: a number of leading bytes that all of its keys share, and
* per key, the four bytes that follow that prefix, as a big-endian `u32`
  (zero-padded if the key is shorter).

Big-endian is what makes the integer comparison agree with the byte order: for
two keys that share the prefix, `a <= b` implies `feature(a) <= feature(b)`.
The search therefore only has to look at real key bytes for the keys whose
feature *equals* the feature of the probe.

Example: a node with prefix `user:` (`prefix_len = 5`).

```text
keys       user:1001    user:1002    user:1010    user:2000
features   "1001"       "1002"       "1010"       "2000"
           0x31303031   0x31303032   0x31303130   0x32303030
```

* Probe `user:1005`, feature `0x31303035`. Two features are smaller, two are
  smaller-or-equal: no feature ties, so the answer is index 2 ("not present,
  belongs before `user:1010`") without dereferencing a single key.
* Probe `user:1002`, feature `0x31303032`. One feature is smaller, two are
  smaller-or-equal: exactly one key ties, and one comparison of the bytes after
  the prefix confirms the hit.

The two counts are computed by one branch-free loop over all 64 lanes
([`count_features`](../src/node.rs)), which LLVM turns into a handful of SIMD
compares. There are no intrinsics in the crate.

## 2. Memory layout

### Entries

Every key/value pair is one heap allocation:

```text
Entry<V>:  [ value: V ][ len: u32 ][ key bytes ... ]
```

Leaves hold pointers to entries. Keeping the key next to the value means a
successful lookup takes one cache miss for both.

### Nodes

Leaves and inner nodes start with the same header. On a 64-bit target with the
default fanout:

```text
Node header                              offset   size
  len         u16    number of keys           0      2
  height      u16    0 for a leaf             2      2
  prefix_len  u32                             4      4
  tail        [u8; 8]  last prefix bytes      8      8
  feats       [u32; 64]                      16    256
  keys        [*const Entry; 60]            272    480

Leaf  = header + prev, next                         768 bytes
Inner = header + children[60] + sizes[60]          1712 bytes
```

* **Fanout 60.** It makes a leaf exactly 768 bytes, a size class of the common
  allocators. A tree of 100 million keys is five levels deep.
* **64 feature lanes for 60 keys.** The count loop then has a fixed trip count
  that is a multiple of every SIMD width, so it needs no scalar tail. Unused
  lanes hold `PAD = u32::MAX`, which is never *smaller* than a real feature,
  so the `<` count needs no masking. A real feature can equal `PAD`, so the
  `<=` count is clamped to `len`.
* **A search reads the first 272 bytes** (`len`, `prefix_len`, `tail`,
  `feats`). The key pointers behind them are touched only for ties.

### Anchors

In an inner node, `keys[i]` is the *anchor* of child `i`: a pointer to the
greatest entry stored anywhere below that child. Anchors are borrowed pointers
to entries that leaves own, so separator keys cost no memory of their own.

This has two consequences worth knowing when reading the code:

* A lookup that hits an anchor is finished: the anchor *is* the entry, so
  `get` returns from the inner node without visiting the leaf.
* When the greatest key of a subtree is removed or a greater one is inserted,
  the anchor has to be redirected on the way back up (`fixup`, `insert_rec`).

`sizes[i]` is the number of entries below child `i`; it is what makes rank
queries logarithmic.

## 3. Searching one node

[`search(n, key, q)`](../src/node.rs) returns the number of keys in the node
that are smaller than `key`, whether the key at that index equals it, and
whether `key` carries the node's prefix.

1. **Prefix check.** If `key` does not start with the node's prefix, it is
   smaller or greater than *every* key of the node, and the comparison of the
   prefix bytes says which.
2. **Feature count.** Otherwise compute `f = feature(key, prefix_len)` and
   count the lanes `< f` and `<= f`.
3. **Tie break.** The keys between the two counts have the same feature as the
   probe. If there are any, binary-search them by comparing the bytes after
   the prefix.

### Hints: not re-checking the prefix at every level

Step 1 would cost a key dereference per level. Two things avoid that.

*The hint.* After searching an inner node, the caller knows how many leading
bytes the probe shares with the anchor it is about to follow: the node's
prefix, plus however many of the four feature bytes are equal. The latter is
`leading_zeros(f ^ anchor_feature) / 8`, a few instructions
([`child_hint`](../src/node.rs)). A child's prefix is a prefix of its anchor
(the anchor is one of the child's keys), so that many bytes of the child's
prefix are already known to match. The hint `q` is passed down and step 1 only
looks at prefix bytes `q..prefix_len`.

In the example above, descending with probe `user:1005` into the child whose
anchor is `user:1010` yields the hint 7: `user:` plus the two equal feature
bytes `10`. If the child's prefix is `user:10`, the prefix check is skipped
entirely.

*The inline tail.* For the bytes that remain, the node keeps a copy of the
last 8 bytes of its prefix in `tail`. A gap of up to 8 bytes is checked
against that copy, inside the cache lines the search reads anyway. Only a gap
longer than 8 bytes falls back to dereferencing `keys[0]`.

### Maintaining the prefix

`prefix_len` does not have to be the *longest* common prefix; any shared
prefix is valid, and a shorter one only makes features less selective. The
code exploits that:

* inserting a key in the middle of a node never changes the prefix (a key
  between two keys that share a prefix shares it too);
* inserting at either end shrinks the prefix if necessary, which recomputes
  all features of that node;
* the prefix is extended to the exact longest common prefix only after a
  split, when both halves are rewritten anyway (`tighten`);
* taking a key out of a leaf leaves its prefix alone, but the repair of the
  nodes above can shrink a prefix: a new first or last anchor may share less with
  the others than the removed one did, and two merged nodes keep only what the
  keys of both share.

## 4. Insertion

`insert` ([`src/map.rs`](../src/map.rs)) descends recursively. At each inner
node it searches, follows the child at the returned index (or the last child,
if the key is greater than every anchor) and passes the hint along.

* **Existing key.** The value is replaced in place. This can happen at an
  inner node, since anchors are entries.
* **Leaf with room.** The key pointer and the feature are shifted in. The
  feature was already computed by the search.
* **Full leaf.** The leaf splits and the parent receives a new slot; a full
  parent splits in turn, and a split of the root adds a level.
* **On the way back up** each inner node increments the subtree size and, if
  the new key became the greatest of its child, redirects the anchor.

### Where to split

A full node that receives one more key is cut evenly, with two exceptions
(`split_point`):

* If the key is appended at the very end of its level (the node is on the
  rightmost spine and the key goes last), the left node keeps everything and
  the new node starts with one key. Ascending inserts therefore fill nodes to
  100% instead of leaving a trail of half-full ones.
* If the key goes to the very front of its level, the left node starts with
  `B / 8 + 1 = 8` keys and the right one keeps 53 (`MERGE_MAX`, see
  [Removal](#5-removal)). Descending inserts therefore leave nodes 88% full.

The front is not a mirror image of the back because of workloads that insert
*and* remove there, such as a priority queue. A map that was built in ascending
order, or cloned, has a completely full first leaf. If a split at the front left
the right node full, inserting a new minimum would split that leaf, the next
`pop_first` would empty the new node and free it, and the insert after that
would split again. The free slots in the right node absorb such inserts instead.

The same can still happen at the back, but only while the last leaf happens to
be exactly full. That is the price of filling nodes completely on ascending
inserts, which are much more common.

### Ascending fast path

Before descending, `insert` compares the new key with the current maximum
(the last key of the last leaf, reachable through the `tail` pointer). If the
new key is greater, its position at every level is known in advance: last.
The descent then skips the feature search on every level; the one comparison
also yields the common prefix length with the maximum, which is all that is
needed to decide whether each node's prefix still holds.

## 5. Removal

`remove` descends like a lookup, takes the entry out of its leaf, and repairs
each inner node on the way back up (`fixup`):

1. A child that became **empty** is freed and its slot removed.
2. A child that fell below half full (`MIN_FILL = 30`) **merges** with its
   left or right sibling, provided the result has at most `MERGE_MAX = 53`
   keys. The slack below 60 keeps a freshly merged node from splitting again
   on the next insert.
3. Otherwise only the **anchor** is redirected, if the removed entry was the
   child's greatest.

Keys are never redistributed between siblings. As a result the tree does not
guarantee the textbook "every node at least half full": a small node next to
siblings that are too full to merge with simply stays small. Whether it fits by
now is only looked at when a key is removed below the small node itself, or below
a sibling that is less than half full as well. A sibling that shrinks to exactly
half does not trigger a merge, so leaves with 1 and with 30 keys in turn, about a
quarter full on average, stay as they are. Checking the siblings on every removal
would avoid that at the price of a cache miss each time. The height shrinks when an
inner root is left with a single child.

`pop_first` and `pop_last` use the same code with a different target: they
walk the leftmost or rightmost spine without comparing any keys.

## 6. Rank queries

* `rank(key)` is a lookup that also sums the sizes of the children to the left
  of the path.
* `get_by_rank(r)` descends by subtracting child sizes until it finds the
  child that contains position `r`.

Both scan up to 60 sizes per level, which is a few cache lines of sequential
adds.

## 7. Iteration

Leaves form a doubly linked list. An iterator is a pair of cursors into that
list plus the number of entries left to yield (`RawRange`); the count alone
decides when it is exhausted, so the two cursors never have to be compared.

`range(a..b)` descends once per bound. Each descent yields a position in a leaf
together with its rank, and the difference of the two ranks is the number of
entries in between. That is why every iterator knows its exact length
(`ExactSizeIterator`) and is double-ended at no extra cost. `range_by_rank` does
the same with positions found by rank.

`count` and `last` therefore do not walk the range, and neither do `min` and `max`
if the items are in key order. `nth` and `nth_back` go from leaf to leaf. The
owning iterator has to step through the entries it leaves out, since it frees
them, but it does not copy their keys.

## 8. Invariants

Per node (documented on `Node` in `src/node.rs`):

* `1 <= len <= 60`;
* the keys are strictly increasing;
* every key has at least `prefix_len` bytes and they all agree on them;
* lane `i` holds the feature of key `i`, and unused lanes hold `PAD`;
* `tail` holds the last `min(8, prefix_len)` bytes of the prefix,
  right-aligned and zero-padded.

Per tree (documented in `src/map.rs`):

* all leaves are at the same depth;
* each anchor is the greatest entry of its child's subtree, and each size is
  that subtree's entry count;
* no reachable node is empty, and an inner root has at least two children;
* the leaf chain visits every leaf in key order, and `head` / `tail` are its
  two ends.

`FbTreeMap::check_invariants` (hidden from the docs) verifies every item of
both lists in `O(n)`. The test suite calls it after every mutation.

## 9. Unsafe code

The tree is built from raw pointers: nodes point at entries, parents at
children, leaves at their neighbours, and anchors alias entries that leaves
own. The conventions that keep this manageable:

* `#![deny(unsafe_op_in_unsafe_fn)]`: every unsafe operation sits in an
  explicit `unsafe` block with a `SAFETY` comment, and every `unsafe fn`
  documents its contract under `# Safety`.
* Node fields are read and written through place expressions on the raw
  pointer, never through a `&mut Node`, so no reference to a whole node exists
  while other pointers into it are live.
* Pointers are stored as `*const`, although the tree changes what they point at.
  With `*mut`, the map and its iterators would be invariant in the type of the
  values. The one type that has to be invariant, `IterMut`, says so itself.
* The public API is entirely safe. Lifetimes of the returned references and
  iterators are tied to the borrow of the map in the usual way.

The unit tests and the differential tests run under Miri with strict
provenance, at both fanouts. See the [README](../README.md#verification) for
what the Lean proofs do and do not say about this code.

## 10. Costs

`n` keys, fanout `B = 60`, height `h = ceil(log_B n)`.

| Operation | Cost |
|---|---|
| `get`, `contains_key`, `rank` | `h` node searches |
| `insert`, `remove` | `h` node searches, plus `O(B)` shifting per modified node |
| ascending `insert` | one key comparison, then `h` nodes visited without a search |
| `pop_first`, `pop_last` | `h` nodes visited without a search |
| `get_by_rank` | `h` nodes, scanning up to `B` sizes in each |
| `first_key_value`, `last_key_value` | `O(1)` |
| `range`, `range_by_rank` | one descent per bound, then `O(1)` per entry |
| `count`, `last`, and `min` and `max` in key order, on a borrowing iterator | `O(1)` |
| `nth(k)`, `nth_back(k)` on a borrowing iterator | `O(k / B)` |
| `iter` | `O(1)` to create, `O(1)` per entry |
| `clone` | `n` ascending inserts (the result is fully packed) |

Memory per entry, beyond the key bytes and the value: 4 bytes for the length
(plus padding of the entry to the alignment of `V`, at least 4), 8 bytes for
the pointer and 4 bytes for the feature in a leaf, and a share of the node
headers and inner nodes. With completely full leaves that comes to about 17
bytes per key; see [benchmarks.md](benchmarks.md#memory) for measurements.

## 11. Relation to other work

The feature comparison, the common-prefix handling and the high fanout come
from the FB+-tree paper cited in the README. This crate implements none of
that paper's concurrency: there are no latches, no versions, and no latch-free
update protocol.

Valkey 9.2 replaces the skiplist behind large sorted sets with a structure it
also calls *fbtree* (Feature B+ tree). This crate is an independent
implementation of the idea, not a port of that code, and its node layout and
tuning are its own.
