# Changelog

## Unreleased

### Added

* All iterators implement `Debug`, which prints the items they have not yielded
  yet.

### Changed

* `range` and `range_mut` find their two ends with two descents of the tree
  instead of four.
* `count`, `last`, `nth` and `nth_back` on the borrowing iterators no longer go
  through the entries one by one, and neither do `min` and `max` where the items
  are in key order. The owning iterator still has to free the entries that these
  methods leave out, but no longer copies their keys.
* `FbTreeMap` and its iterators, except for the mutable ones, are now covariant in
  the type of the values, like those of `BTreeMap`: a map of `&'static str` can be
  used where a map of `&'a str` is asked for.

## 0.2.0

The types and functions of the crate are the same as in 0.1.0. This is a
breaking release only because a Cargo feature was removed.

### Breaking

* The Cargo feature `tiny-nodes` is gone. It shrank the nodes from 60 keys to 4
  for this crate's own tests. Because Cargo unifies features, a single crate
  that enabled it slowed the tree down for every other crate in the same build.
  If you enabled it, remove it from your `Cargo.toml`; nothing takes its place.
  The tests now use the compiler flag `--cfg fbtree_tiny_nodes`.

### Fixed

* If the destructor of a value panics while a map is dropped or cleared, or
  while its `into_iter()` is dropped, the remaining values are now dropped and
  all memory is freed, as with `BTreeMap`. 0.1.0 leaked them.

### Changed

* Inserting a new minimum and popping it again, as a priority queue does, is
  about four times as fast on maps built in ascending order and on clones.
  0.1.0 split a node and freed it again every time.
* Inserting keys in descending order now leaves nodes 88% full instead of 100%.
  The overhead of such a map grows from 17.3 to 19.1 bytes per key.
* Freeing a large map takes up to 10% longer.

## 0.1.0

First release.
