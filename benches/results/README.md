# Raw benchmark output

The unedited standard output of the benchmark programs, as published in
[`docs/benchmarks.md`](../../docs/benchmarks.md).

| File | Command |
|---|---|
| `throughput-<n>-run<k>.txt` | `cargo bench --bench throughput -- <n>`, run number `k` of three |
| `memory.txt` | `cargo bench --bench memory` |

Apple M4 Pro, 24 GB RAM, macOS 27.0.1, Rust 1.97.0, 2026-11-28. The three
throughput runs of each size are separate processes started one after another
on a personal computer in normal use (not an isolated benchmarking host); the
tables in `docs/benchmarks.md` show the per-cell median.

Columns are nanoseconds per operation for this crate (labelled `fbtree`) and
for `BTreeMap<Box<[u8]>, u64>`, followed by `BTreeMap` time divided by `fbtree`
time.
