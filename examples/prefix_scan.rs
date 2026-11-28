//! Prefix scans, prefix counts and pagination over hierarchical keys.
//!
//! ```text
//! cargo run --example prefix_scan
//! ```
//!
//! Keys that share a prefix are adjacent in a byte-ordered map, so "everything
//! under `src/`" is the key range from `src/` up to (but excluding) the first
//! string that no longer starts with `src/`. With rank queries the *number* of
//! keys under a prefix is the difference of two ranks: two `O(log n)` descents,
//! whatever the size of the range.

use feature_btree::FbTreeMap;

/// The smallest byte string that is greater than every string starting with
/// `prefix`, or `None` if there is no such string (the prefix is empty or
/// consists of `0xff` bytes only).
fn prefix_end(prefix: &[u8]) -> Option<Vec<u8>> {
    let mut end = prefix.to_vec();
    while let Some(last) = end.pop() {
        if last < 0xff {
            end.push(last + 1);
            return Some(end);
        }
    }
    None
}

/// All entries whose key starts with `prefix`, in key order.
fn scan<'a, V>(map: &'a FbTreeMap<V>, prefix: &[u8]) -> feature_btree::iter::Iter<'a, V> {
    match prefix_end(prefix) {
        Some(end) => map.range(prefix..end.as_slice()),
        None => map.range(prefix..),
    }
}

/// Number of keys below `key`, whether or not `key` itself is present.
fn rank_of<V>(map: &FbTreeMap<V>, key: &[u8]) -> usize {
    match map.rank(key) {
        Ok(r) | Err(r) => r,
    }
}

/// Number of keys starting with `prefix`, without visiting them.
fn count<V>(map: &FbTreeMap<V>, prefix: &[u8]) -> usize {
    let end = prefix_end(prefix).map_or(map.len(), |end| rank_of(map, &end));
    end - rank_of(map, prefix)
}

fn main() {
    // File path -> size in bytes.
    let files: FbTreeMap<u64> = [
        ("Cargo.toml", 1_090),
        ("README.md", 9_800),
        ("benches/memory.rs", 3_400),
        ("benches/throughput.rs", 8_900),
        ("docs/benchmarks.md", 7_200),
        ("docs/design.md", 14_500),
        ("lean/FbTree/Search.lean", 24_100),
        ("lean/FbTree/Theorems.lean", 9_300),
        ("lean/FbTree/Tree.lean", 12_700),
        ("lean/Main.lean", 4_400),
        ("src/debug.rs", 8_200),
        ("src/iter.rs", 10_400),
        ("src/lib.rs", 2_300),
        ("src/map.rs", 36_900),
        ("src/node.rs", 34_800),
        ("src/set.rs", 5_600),
        ("tests/conformance.rs", 9_700),
        ("tests/model.rs", 12_100),
    ]
    .into_iter()
    .collect();

    println!("files under src/:");
    for (path, size) in scan(&files, b"src/") {
        println!("  {:<24} {size:>6} bytes", String::from_utf8_lossy(path));
    }
    let total: u64 = scan(&files, b"src/").map(|(_, size)| size).sum();
    println!("  total {total} bytes");

    println!();
    for prefix in ["src/", "lean/", "lean/FbTree/", "no-such-dir/", ""] {
        println!("{:>2} files under {prefix:?}", count(&files, prefix.as_bytes()));
    }
    assert_eq!(
        count(&files, b"lean/FbTree/"),
        scan(&files, b"lean/FbTree/").count()
    );
    assert_eq!(count(&files, b""), files.len());

    // Pagination by rank: page 3 with 5 entries per page, found directly.
    println!("\npage 3 (5 per page):");
    for (path, _) in files.range_by_rank(10..15) {
        println!("  {}", String::from_utf8_lossy(path));
    }
}
