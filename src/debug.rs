//! Self-checks used by the test suite and by the Lean conformance harness.
//!
//! Everything public in here is `#[doc(hidden)]`: it exists for the tests in
//! `tests/` and is not part of the supported API.

use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write;
use core::ptr;

use crate::map::FbTreeMap;
use crate::node::*;

/// State of the in-order walk done by [`check_node`].
struct Walk<V> {
    /// Leaf expected next in the chain.
    leaf: *mut Leaf<V>,
    prev_leaf: *mut Leaf<V>,
    /// Greatest key seen so far.
    prev_key: *mut Entry<V>,
    /// Number of entries seen so far.
    count: usize,
}

impl<V> FbTreeMap<V> {
    /// Verifies every structural invariant of the tree and panics with a
    /// description of the first violation.
    ///
    /// This is `O(n)` and meant for tests and debugging. The checked
    /// invariants are exactly the hypotheses under which the Lean development
    /// in `lean/` proves the search and update algorithms correct.
    #[doc(hidden)]
    pub fn check_invariants(&self) {
        if self.root.is_null() {
            assert!(
                self.len == 0 && self.head.is_null() && self.tail.is_null(),
                "empty tree has stale fields"
            );
            return;
        }
        let mut w = Walk {
            leaf: self.head,
            prev_leaf: ptr::null_mut(),
            prev_key: ptr::null_mut(),
            count: 0,
        };
        // SAFETY: read-only walk over live nodes.
        unsafe {
            let size = check_node(self.root, &mut w);
            assert_eq!(size, self.len, "len does not match the number of entries");
            assert!(w.leaf.is_null(), "leaf chain continues past the last leaf");
            assert!(w.prev_leaf == self.tail, "tail does not point at the last leaf");
            let r = self.root;
            assert!(
                (*r).height == 0 || (*r).len >= 2,
                "inner root with a single child"
            );
        }
    }

    /// Renders the shape of the tree: a leaf is `[k1,k2,...]` with keys in
    /// hex, an inner node is `(child child ...)`. The empty tree is `[]`.
    #[doc(hidden)]
    pub fn debug_shape(&self) -> String {
        let mut s = String::new();
        if self.root.is_null() {
            s.push_str("[]");
        } else {
            // SAFETY: read-only walk over live nodes.
            unsafe { shape(self.root, &mut s) };
        }
        s
    }
}

/// Appends the shape of the subtree of `n` to `out` (see `debug_shape`).
///
/// # Safety
/// `n` must be the root of a subtree of live nodes.
unsafe fn shape<V>(n: *const Node<V>, out: &mut String) {
    // SAFETY: `n` is a live node.
    unsafe {
        let len = (*n).len as usize;
        if (*n).height == 0 {
            out.push('[');
            for i in 0..len {
                if i > 0 {
                    out.push(',');
                }
                for b in key_at(n, i) {
                    let _ = write!(out, "{b:02x}");
                }
            }
            out.push(']');
        } else {
            let inner = n as *const Inner<V>;
            out.push('(');
            for i in 0..len {
                shape((*inner).children[i], out);
            }
            out.push(')');
        }
    }
}

/// Checks the subtree of `n` and returns its number of entries.
///
/// # Safety
/// `n` must be the root of a subtree of live nodes and entries. (The
/// invariants themselves are what is being checked; only liveness is
/// assumed.)
unsafe fn check_node<V>(n: *mut Node<V>, w: &mut Walk<V>) -> usize {
    // SAFETY: `n` is a live node.
    unsafe {
        let len = (*n).len as usize;
        let p = (*n).prefix_len as usize;
        assert!((1..=B).contains(&len), "node length {len} out of range");
        // Prefix and feature invariants.
        let k0 = key_at(n, 0);
        assert!(k0.len() >= p, "prefix_len exceeds a key length");
        for i in 0..LANES {
            if i < len {
                let k = key_at(n, i);
                assert!(
                    k.len() >= p && k[..p] == k0[..p],
                    "key {i} does not carry the node prefix"
                );
                assert_eq!((*n).feats[i], feature(k, p), "stale feature in lane {i}");
                if i > 0 {
                    assert!(key_at(n, i - 1) < k, "keys of a node are not strictly increasing");
                }
            } else {
                assert_eq!((*n).feats[i], PAD, "unused lane {i} is not padded");
            }
        }
        let t = p.min(TAIL);
        assert_eq!((&(*n).tail)[TAIL - t..], k0[p - t..p], "stale prefix tail");
        assert!(
            (&(*n).tail)[..TAIL - t].iter().all(|&b| b == 0),
            "prefix tail is not zero-padded"
        );
        if (*n).height == 0 {
            let leaf = n as *mut Leaf<V>;
            assert!(leaf == w.leaf, "leaf chain order differs from tree order");
            assert!((*leaf).prev == w.prev_leaf, "broken prev link");
            if !w.prev_key.is_null() {
                assert!(
                    Entry::key(w.prev_key) < k0,
                    "keys are not increasing across leaves"
                );
            }
            w.prev_leaf = leaf;
            w.leaf = (*leaf).next;
            w.prev_key = last_key(n);
            w.count += len;
            return len;
        }
        let inner = n as *mut Inner<V>;
        let mut total = 0;
        for i in 0..len {
            let c = (*inner).children[i];
            assert_eq!((*c).height + 1, (*n).height, "child height mismatch");
            let size = check_node(c, w);
            assert_eq!((*inner).sizes[i], size, "stale subtree size");
            assert!(
                (*n).keys[i] == last_key(c),
                "anchor is not the child's greatest entry"
            );
            assert!((*n).keys[i] == w.prev_key, "anchor is not the subtree maximum");
            total += size;
        }
        total
    }
}

/// Output of [`search_probe`]: the fields of the internal search result plus
/// the hint the search would pass down for every key of the node.
#[doc(hidden)]
#[derive(Debug, PartialEq, Eq)]
pub struct SearchProbe {
    pub idx: usize,
    pub eq: bool,
    pub prefix_ok: bool,
    pub feat: u32,
    pub hints: Vec<usize>,
}

/// Runs the internal node search on a node built from `keys`, for the
/// conformance tests against the Lean model of that search.
///
/// `keys` must be strictly increasing, at most `NODE_CAPACITY` long and share
/// their first `prefix_len` bytes; `q` must be a valid hint, i.e. the first
/// `min(q, prefix_len)` bytes of the keys must be a prefix of `probe`.
///
/// # Panics
/// Panics if the arguments violate those requirements.
#[doc(hidden)]
pub fn search_probe(keys: &[&[u8]], prefix_len: usize, probe: &[u8], q: usize) -> SearchProbe {
    assert!(keys.len() <= B, "too many keys");
    assert!(
        keys.windows(2).all(|w| w[0] < w[1]),
        "keys not strictly increasing"
    );
    assert!(keys
        .iter()
        .all(|k| k.len() >= prefix_len && k[..prefix_len] == keys[0][..prefix_len]));
    assert!(!keys.is_empty() || prefix_len == 0);
    if let Some(k0) = keys.first() {
        let m = q.min(prefix_len);
        assert!(probe.len() >= m && probe[..m] == k0[..m], "invalid hint");
    }
    let leaf = new_leaf::<()>();
    let n = leaf as *mut Node<()>;
    // SAFETY: `n` is a fresh leaf; the asserts above establish the node
    // invariants and the validity of the hint.
    unsafe {
        if let Some(k0) = keys.first() {
            set_prefix_len(n, prefix_len, k0);
        }
        for (i, k) in keys.iter().enumerate() {
            leaf_insert_key(n, i, Entry::new(k, ()), feature(k, prefix_len));
        }
        let fd = search(n, probe, q);
        let hints = (0..keys.len()).map(|i| child_hint(n, &fd, i, probe, q)).collect();
        for i in 0..keys.len() {
            Entry::free((*n).keys[i]);
        }
        free_node(n);
        SearchProbe {
            idx: fd.idx,
            eq: fd.eq,
            prefix_ok: fd.prefix_ok,
            feat: fd.feat,
            hints,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    extern crate std;
    use std::format;

    /// Requires the common prefix recorded in every node below `n` to be the
    /// longest one its keys share.
    ///
    /// # Safety
    /// `n` must be the root of a subtree of live nodes and entries.
    unsafe fn check_prefixes<V>(n: *const Node<V>) {
        // SAFETY: `n` is a live node.
        unsafe {
            let len = (*n).len as usize;
            let longest = lcp(key_at(n, 0), key_at(n, len - 1));
            assert_eq!((*n).prefix_len as usize, longest, "height {}", (*n).height);
            if (*n).height > 0 {
                for i in 0..len {
                    check_prefixes((*(n as *const Inner<V>)).children[i]);
                }
            }
        }
    }

    /// As long as nothing is removed, every node knows the longest prefix of its
    /// keys. This is about speed only, which is why `check_invariants` does not
    /// ask for it: with a shorter prefix the features tell fewer keys apart, and
    /// a search has to dereference more of them.
    #[test]
    fn inserts_keep_the_longest_prefix() {
        let n = if cfg!(miri) { 80 } else { 20_000u64 };
        let orders: [fn(u64, u64) -> u64; 3] = [
            |i, _| i,
            |i, n| n - 1 - i,
            // Coprime to both values of `n`, so this visits every key once.
            |i, n| i * 7919 % n,
        ];
        for order in orders {
            let mut m = FbTreeMap::new();
            for i in 0..n {
                let i = order(i, n);
                let key = format!("https://example.com/{}/item/{i:06}/view", i % 7);
                m.insert(key.as_bytes(), i);
            }
            assert_eq!(m.len(), n as usize);
            m.check_invariants();
            // SAFETY: the map is not empty, and all its nodes are live.
            unsafe { check_prefixes(m.root) };
        }
    }
}
