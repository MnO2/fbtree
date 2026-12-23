//! Node layout and the intra-node algorithms (feature search, key shifting,
//! prefix maintenance).
//!
//! Everything in here works on raw pointers. The functions are `unsafe` and
//! rely on the structural invariants documented on [`Node`]; those invariants
//! are checked exhaustively by `FbTreeMap::check_invariants` in the test
//! suite.
//!
//! ## Layout
//!
//! On a 64-bit target with the default fanout of 60:
//!
//! ```text
//! Node (header shared by both kinds)      offset   size
//!   len         u16                            0      2
//!   height      u16                            2      2
//!   prefix_len  u32                            4      4
//!   tail        [u8; 8]                        8      8
//!   feats       [u32; 64]                     16    256
//!   keys        [*const Entry; 60]           272    480
//!                                                   752
//! Leaf  = Node + prev + next                        768 bytes
//! Inner = Node + children[60] + sizes[60]          1712 bytes
//! ```
//!
//! A search reads `len`, `prefix_len`, `tail` and `feats` (the first 272
//! bytes) and touches `keys` only for the lanes whose feature ties with the
//! probe.
//!
//! ## Conventions
//!
//! * "Live" means allocated by [`new_leaf`] / [`new_inner`] / [`Entry::new`]
//!   and not yet freed.
//! * A node is addressed as `*mut Node<V>` whatever its kind; `height` tells
//!   whether the allocation is a [`Leaf`] (0) or an [`Inner`] (> 0). Both are
//!   `repr(C)` with the header first, so the casts are layout-compatible.
//! * Fields are accessed through place expressions on the raw pointer
//!   (`(*n).field`, `addr_of!`), never through a `&mut Node`. A reference is
//!   only ever formed to a single field, and only for the duration of one
//!   expression.
//! * Pointers are *stored* as `*const`, in nodes and in the types built on them,
//!   although the tree owns what they point at and changes it (`cast_mut`).
//!   With `*mut`, all these types would be invariant in `V`, and a map of
//!   `&'static str` could not be used as a map of `&'a str`.

use alloc::alloc::{alloc, dealloc, handle_alloc_error};
use alloc::boxed::Box;
use core::alloc::Layout;
use core::cmp::Ordering;
use core::{mem, ptr, slice};

/// Maximum number of keys (leaf) or children (inner node) per node.
///
/// 60 makes a leaf exactly 768 bytes on 64-bit targets, which is a size class
/// of jemalloc, mimalloc and the macOS allocator.
#[cfg(not(fbtree_tiny_nodes))]
pub(crate) const B: usize = 60;
#[cfg(fbtree_tiny_nodes)]
pub(crate) const B: usize = 4;

/// Number of feature lanes per node. Always a full multiple of every SIMD
/// width so the counting loop has a fixed trip count and no tail.
pub(crate) const LANES: usize = 64;

/// A child with fewer than `MIN_FILL` keys after a removal tries to merge
/// with a sibling.
pub(crate) const MIN_FILL: usize = B / 2;

/// Two siblings are merged only if the result has at most `MERGE_MAX` keys.
/// The slack below `B` keeps a freshly merged node from splitting again on
/// the very next insert.
pub(crate) const MERGE_MAX: usize = B - B / 8;

/// Number of trailing prefix bytes a node keeps inline (see `Node::tail`).
pub(crate) const TAIL: usize = 8;

/// Feature value of unused lanes. Never smaller than any real feature, so the
/// `<` count needs no masking.
pub(crate) const PAD: u32 = u32::MAX;

const _: () = assert!(B >= 2 && B < LANES && MERGE_MAX <= B && MIN_FILL >= 1);

// ---------------------------------------------------------------------------
// Entries
// ---------------------------------------------------------------------------

/// A heap-allocated key/value pair. The key bytes are stored inline, directly
/// after `len`, so one allocation (and one cache miss) covers both.
#[repr(C)]
pub(crate) struct Entry<V> {
    pub(crate) value: V,
    len: u32,
    // key bytes follow at `KEY_OFFSET`
}

impl<V> Entry<V> {
    const KEY_OFFSET: usize = mem::offset_of!(Entry<V>, len) + mem::size_of::<u32>();

    #[inline]
    fn layout(key_len: usize) -> Layout {
        let size = match Self::KEY_OFFSET.checked_add(key_len) {
            Some(s) => s.max(mem::size_of::<Self>()),
            None => panic!("feature-btree: key too large"),
        };
        match Layout::from_size_align(size, mem::align_of::<Self>()) {
            Ok(l) => l,
            Err(_) => panic!("feature-btree: key too large"),
        }
    }

    /// Allocates a new entry.
    ///
    /// # Panics
    /// Panics if `key` is longer than `u32::MAX` bytes. A truncated `len`
    /// would free the entry with the wrong layout.
    pub(crate) fn new(key: &[u8], value: V) -> *mut Self {
        assert!(key.len() <= u32::MAX as usize, "feature-btree: key too large");
        let layout = Self::layout(key.len());
        // SAFETY: the layout has non-zero size (it contains at least `len`).
        unsafe {
            let p = alloc(layout) as *mut Self;
            if p.is_null() {
                handle_alloc_error(layout);
            }
            ptr::addr_of_mut!((*p).value).write(value);
            ptr::addr_of_mut!((*p).len).write(key.len() as u32);
            ptr::copy_nonoverlapping(key.as_ptr(), (p as *mut u8).add(Self::KEY_OFFSET), key.len());
            p
        }
    }

    /// # Safety
    /// `p` must point to a live entry; the returned slice must not outlive it.
    #[inline(always)]
    pub(crate) unsafe fn key<'a>(p: *const Self) -> &'a [u8] {
        #[cfg(test)]
        tests::KEY_READS.with(|n| n.set(n.get() + 1));
        // SAFETY: upheld by the caller, see the function contract.
        unsafe { slice::from_raw_parts((p as *const u8).add(Self::KEY_OFFSET), (*p).len as usize) }
    }

    /// The key and the value of the entry.
    ///
    /// # Safety
    /// `p` must point to a live entry. The returned references must not outlive
    /// it, and the value must not be changed while they exist.
    #[inline(always)]
    pub(crate) unsafe fn pair<'a>(p: *const Self) -> (&'a [u8], &'a V) {
        // SAFETY: upheld by the caller, see the function contract.
        unsafe { (Self::key(p), &(*p).value) }
    }

    /// The key and the value of the entry, for changing the value.
    ///
    /// # Safety
    /// `p` must point to a live entry. The returned references must not outlive
    /// it, and there must be no other reference to the value while they exist.
    #[inline(always)]
    pub(crate) unsafe fn pair_mut<'a>(p: *mut Self) -> (&'a [u8], &'a mut V) {
        // SAFETY: upheld by the caller, see the function contract.
        unsafe { (Self::key(p), &mut (*p).value) }
    }

    /// Frees the entry and returns its value.
    ///
    /// # Safety
    /// `p` must point to a live entry that is not referenced anywhere else.
    pub(crate) unsafe fn free(p: *mut Self) -> V {
        // SAFETY: upheld by the caller, see the function contract.
        unsafe {
            let value = ptr::addr_of!((*p).value).read();
            let layout = Self::layout((*p).len as usize);
            dealloc(p as *mut u8, layout);
            value
        }
    }

    /// Frees the entry and returns an owned copy of the key plus the value.
    ///
    /// # Safety
    /// Same as [`Entry::free`].
    pub(crate) unsafe fn into_parts(p: *mut Self) -> (Box<[u8]>, V) {
        // SAFETY: upheld by the caller, see the function contract.
        unsafe {
            let key: Box<[u8]> = Box::from(Self::key(p));
            (key, Self::free(p))
        }
    }
}

// ---------------------------------------------------------------------------
// Nodes
// ---------------------------------------------------------------------------

/// Header shared by leaves and inner nodes.
///
/// Invariants (for a node reachable from the tree, between operations):
///
/// * `1 <= len <= B`.
/// * `keys[..len]` are strictly increasing. In a leaf they are the entries the
///   leaf owns; in an inner node `keys[i]` is the *anchor* of child `i`: a
///   borrowed pointer to the greatest entry stored in that child's subtree.
/// * every key in `keys[..len]` has at least `prefix_len` bytes, and all of
///   them agree on their first `prefix_len` bytes (`prefix_len` need not be
///   the *longest* such value).
/// * `feats[i] == feature(keys[i], prefix_len)` for `i < len` and
///   `feats[i] == PAD` for `i >= len`. Because keys are sorted and share the
///   prefix, `feats[..len]` is non-decreasing.
/// * `tail` is a copy of the last `min(TAIL, prefix_len)` bytes of the common
///   prefix, right-aligned, the unused leading bytes being zero.
#[repr(C)]
pub(crate) struct Node<V> {
    pub(crate) len: u16,
    /// 0 for leaves.
    pub(crate) height: u16,
    pub(crate) prefix_len: u32,
    /// The last bytes of the common prefix. A descent usually arrives with
    /// all but a few prefix bytes already verified; the copy lets `search`
    /// verify the rest without dereferencing a key.
    pub(crate) tail: [u8; TAIL],
    pub(crate) feats: [u32; LANES],
    pub(crate) keys: [*const Entry<V>; B],
}

/// Leaf node. `base.keys[..len]` are the entries the leaf owns; `prev` and
/// `next` link all leaves in key order (null at the two ends).
#[repr(C)]
pub(crate) struct Leaf<V> {
    pub(crate) base: Node<V>,
    pub(crate) prev: *const Leaf<V>,
    pub(crate) next: *const Leaf<V>,
}

/// Inner node. `sizes[i]` is the number of entries in the subtree of
/// `children[i]`; all children have height `base.height - 1` and are
/// non-empty.
#[repr(C)]
pub(crate) struct Inner<V> {
    pub(crate) base: Node<V>,
    pub(crate) children: [*const Node<V>; B],
    pub(crate) sizes: [usize; B],
}

/// Header of an empty node: no keys, no prefix, every lane padded.
fn empty_base<V>(height: u16) -> Node<V> {
    Node {
        len: 0,
        height,
        prefix_len: 0,
        tail: [0; TAIL],
        feats: [PAD; LANES],
        keys: [ptr::null(); B],
    }
}

/// Allocates an empty, unlinked leaf.
pub(crate) fn new_leaf<V>() -> *mut Leaf<V> {
    Box::into_raw(Box::new(Leaf {
        base: empty_base(0),
        prev: ptr::null(),
        next: ptr::null(),
    }))
}

/// Allocates an empty inner node of the given height (`> 0`).
pub(crate) fn new_inner<V>(height: u16) -> *mut Inner<V> {
    debug_assert!(height > 0);
    Box::into_raw(Box::new(Inner {
        base: empty_base(height),
        children: [ptr::null(); B],
        sizes: [0; B],
    }))
}

/// Frees the memory of a single node (not its entries, not its children).
///
/// # Safety
/// `n` must have been created by [`new_leaf`] / [`new_inner`] and not freed.
pub(crate) unsafe fn free_node<V>(n: *mut Node<V>) {
    // SAFETY: upheld by the caller, see the function contract.
    unsafe {
        if (*n).height == 0 {
            drop(Box::from_raw(n as *mut Leaf<V>));
        } else {
            drop(Box::from_raw(n as *mut Inner<V>));
        }
    }
}

// ---------------------------------------------------------------------------
// Byte-string helpers
// ---------------------------------------------------------------------------

/// The four bytes of `key` starting at offset `p`, big-endian, zero-padded
/// when the key is too short.
///
/// For keys sharing their first `p` bytes this is monotone:
/// `a <= b` implies `feature(a, p) <= feature(b, p)`.
#[inline(always)]
pub(crate) fn feature(key: &[u8], p: usize) -> u32 {
    let len = key.len();
    if len >= p + 4 {
        // SAFETY: `p + 4 <= len`.
        u32::from_be_bytes(unsafe { *(key.as_ptr().add(p) as *const [u8; 4]) })
    } else {
        let mut f = 0u32;
        let mut i = p;
        let mut shift = 24;
        while i < len {
            f |= (key[i] as u32) << shift;
            shift -= 8;
            i += 1;
        }
        f
    }
}

/// Length of the longest common prefix of `a` and `b`.
#[inline]
pub(crate) fn lcp(a: &[u8], b: &[u8]) -> usize {
    let n = a.len().min(b.len());
    let mut i = 0;
    while i + 8 <= n {
        // SAFETY: `i + 8 <= n <= len` of both slices.
        let (x, y) = unsafe {
            (
                u64::from_le_bytes(*(a.as_ptr().add(i) as *const [u8; 8])),
                u64::from_le_bytes(*(b.as_ptr().add(i) as *const [u8; 8])),
            )
        };
        if x != y {
            return i + ((x ^ y).trailing_zeros() / 8) as usize;
        }
        i += 8;
    }
    while i < n && a[i] == b[i] {
        i += 1;
    }
    i
}

/// Counts the lanes strictly below `f` and the lanes below-or-equal `f`.
///
/// This is the SIMD kernel of the tree: a fixed 64-iteration, branch-free
/// loop that LLVM turns into 16 NEON / 16 SSE2 / 8 AVX2 / 4 AVX-512 compares.
#[inline(always)]
pub(crate) fn count_features(feats: &[u32; LANES], f: u32) -> (usize, usize) {
    let mut lt = 0u32;
    let mut le = 0u32;
    for &x in feats.iter() {
        lt += (x < f) as u32;
        le += (x <= f) as u32;
    }
    (lt as usize, le as usize)
}

// ---------------------------------------------------------------------------
// Search
// ---------------------------------------------------------------------------

/// Result of searching one node.
#[derive(Clone, Copy)]
pub(crate) struct Found {
    /// Number of keys in the node that are strictly smaller than the probe.
    pub(crate) idx: usize,
    /// `true` iff `keys[idx]` equals the probe.
    pub(crate) eq: bool,
    /// `true` iff the probe starts with the node's common prefix.
    pub(crate) prefix_ok: bool,
    /// `feature(probe, prefix_len)`; only meaningful when `prefix_ok`.
    pub(crate) feat: u32,
}

/// Lower-bound search of `key` in node `n`.
///
/// `q` is a hint: the caller guarantees that the first `min(q, prefix_len)`
/// bytes of the node's common prefix are a prefix of `key`. `q = 0` is always
/// valid.
///
/// # Safety
/// `n` must point to a live node satisfying the invariants on [`Node`]
/// (an empty node is allowed if its `prefix_len` is 0).
#[inline]
pub(crate) unsafe fn search<V>(n: *const Node<V>, key: &[u8], q: usize) -> Found {
    // SAFETY: upheld by the caller, see the function contract.
    unsafe {
        let len = (*n).len as usize;
        let p = (*n).prefix_len as usize;
        if q < p {
            // Bytes `q..p` of the common prefix are unverified. The last
            // `TAIL` of them are stored inline; for a longer gap take them
            // from a key (any key of the node carries the prefix).
            let end = key.len().min(p);
            let gap = p - q;
            let ord = if gap <= TAIL {
                key[q..end].cmp(&(&(*n).tail)[TAIL - gap..])
            } else {
                let k0 = Entry::key((*n).keys[0]);
                key[q..end].cmp(&k0[q..p])
            };
            match ord {
                // Below the prefix (or a proper prefix of it): smaller than all.
                Ordering::Less => {
                    return Found {
                        idx: 0,
                        eq: false,
                        prefix_ok: false,
                        feat: 0,
                    }
                }
                // Above the prefix: greater than all.
                Ordering::Greater => {
                    return Found {
                        idx: len,
                        eq: false,
                        prefix_ok: false,
                        feat: 0,
                    }
                }
                Ordering::Equal => {}
            }
        }
        let f = feature(key, p);
        let (lt, le) = count_features(&(*n).feats, f);
        let mut lo = lt;
        let mut hi = if le < len { le } else { len };
        let mut eq = false;
        if lo < hi {
            // Keys `lo..hi` have the same feature as the probe; only they need a
            // real comparison (and therefore a pointer dereference).
            let suffix = &key[p..];
            while lo < hi {
                let mid = (lo + hi) / 2;
                let km = Entry::key(*(*n).keys.get_unchecked(mid));
                match km[p..].cmp(suffix) {
                    Ordering::Less => lo = mid + 1,
                    Ordering::Greater => hi = mid,
                    Ordering::Equal => {
                        lo = mid;
                        eq = true;
                        break;
                    }
                }
            }
        }
        Found {
            idx: lo,
            eq,
            prefix_ok: true,
            feat: f,
        }
    }
}

/// Hint to pass to [`search`] on child `i` after `search(n, key, q)` returned
/// `fd`: the first `min(hint, len(anchor))` bytes of `keys[i]` are a prefix of
/// `key`. Since a child's common prefix is a prefix of its anchor, the hint is
/// valid for the child.
///
/// # Safety
/// Same as [`search`]; additionally `i < len`.
#[inline(always)]
pub(crate) unsafe fn child_hint<V>(n: *const Node<V>, fd: &Found, i: usize, key: &[u8], q: usize) -> usize {
    // SAFETY: upheld by the caller, see the function contract.
    unsafe {
        let p = (*n).prefix_len as usize;
        if !fd.prefix_ok {
            return if q < p { q } else { p };
        }
        let x = fd.feat ^ *(*n).feats.get_unchecked(i);
        let same = if x == 0 {
            4
        } else {
            (x.leading_zeros() / 8) as usize
        };
        let avail = key.len() - p;
        p + if same < avail { same } else { avail }
    }
}

// ---------------------------------------------------------------------------
// Key array maintenance (shared by leaves and inner nodes)
// ---------------------------------------------------------------------------

/// The bytes of `keys[i]`.
///
/// # Safety
/// `n` must point to a live node and `i < len`. The returned slice borrows
/// the entry and must not outlive it.
#[inline(always)]
pub(crate) unsafe fn key_at<'a, V>(n: *const Node<V>, i: usize) -> &'a [u8] {
    // SAFETY: upheld by the caller, see the function contract.
    unsafe {
        debug_assert!(i < (*n).len as usize);
        Entry::key(*(*n).keys.get_unchecked(i))
    }
}

/// The greatest entry of the node, `keys[len - 1]`.
///
/// # Safety
/// `n` must point to a live, non-empty node.
#[inline(always)]
pub(crate) unsafe fn last_key<V>(n: *const Node<V>) -> *const Entry<V> {
    // SAFETY: upheld by the caller, see the function contract.
    unsafe {
        debug_assert!((*n).len > 0);
        *(*n).keys.get_unchecked((*n).len as usize - 1)
    }
}

/// Pointer to `keys[0]`, derived without creating a reference to the array.
///
/// # Safety
/// `n` must point to a live node.
#[inline(always)]
unsafe fn keys_ptr<V>(n: *mut Node<V>) -> *mut *const Entry<V> {
    // SAFETY: upheld by the caller, see the function contract.
    unsafe { ptr::addr_of_mut!((*n).keys) as *mut *const Entry<V> }
}

/// Pointer to `feats[0]`, derived without creating a reference to the array.
///
/// # Safety
/// `n` must point to a live node.
#[inline(always)]
unsafe fn feats_ptr<V>(n: *mut Node<V>) -> *mut u32 {
    // SAFETY: upheld by the caller, see the function contract.
    unsafe { ptr::addr_of_mut!((*n).feats) as *mut u32 }
}

/// Pointer to `children[0]`, derived without creating a reference to the array.
///
/// # Safety
/// `n` must point to a live inner node.
#[inline(always)]
unsafe fn children_ptr<V>(n: *mut Inner<V>) -> *mut *const Node<V> {
    // SAFETY: upheld by the caller, see the function contract.
    unsafe { ptr::addr_of_mut!((*n).children) as *mut *const Node<V> }
}

/// Pointer to `sizes[0]`, derived without creating a reference to the array.
///
/// # Safety
/// `n` must point to a live inner node.
#[inline(always)]
unsafe fn sizes_ptr<V>(n: *mut Inner<V>) -> *mut usize {
    // SAFETY: upheld by the caller, see the function contract.
    unsafe { ptr::addr_of_mut!((*n).sizes) as *mut usize }
}

/// Sets the prefix length and the inline copy of the prefix tail. `sample` is
/// any byte string that starts with the new prefix. Features are not touched.
///
/// # Safety
/// `n` must point to a live node and `p <= sample.len()`. The caller is
/// responsible for making the features match the new prefix length.
#[inline]
pub(crate) unsafe fn set_prefix_len<V>(n: *mut Node<V>, p: usize, sample: &[u8]) {
    // SAFETY: upheld by the caller, see the function contract.
    unsafe {
        debug_assert!(sample.len() >= p);
        let t = if p < TAIL { p } else { TAIL };
        let mut tail = [0u8; TAIL];
        tail[TAIL - t..].copy_from_slice(&sample[p - t..p]);
        (*n).tail = tail;
        (*n).prefix_len = p as u32;
    }
}

/// Recomputes every feature of a non-empty node for a new prefix length.
/// Costs one key dereference per key, so callers avoid it on hot paths.
///
/// # Safety
/// `n` must point to a live, non-empty node whose keys all have at least `p`
/// bytes and agree on their first `p` bytes.
pub(crate) unsafe fn set_prefix<V>(n: *mut Node<V>, p: usize) {
    // SAFETY: upheld by the caller, see the function contract.
    unsafe {
        let len = (*n).len as usize;
        debug_assert!(len > 0);
        set_prefix_len(n, p, key_at(n, 0));
        let feats = feats_ptr(n);
        for i in 0..len {
            *feats.add(i) = feature(key_at(n, i), p);
        }
    }
}

/// Makes the node's prefix compatible with `key` (which is about to be added
/// at one of the two ends of a non-empty node).
///
/// Comparing against `keys[0]` alone is enough: every key of the node carries
/// the prefix, so `lcp(key, keys[0]) >= prefix_len` iff `key` carries it too.
///
/// # Safety
/// `n` must point to a live, non-empty node satisfying the invariants on
/// [`Node`].
pub(crate) unsafe fn shrink_prefix_for<V>(n: *mut Node<V>, key: &[u8]) {
    // SAFETY: upheld by the caller, see the function contract.
    unsafe {
        debug_assert!((*n).len > 0);
        let p = (*n).prefix_len as usize;
        let l = lcp(key, key_at(n, 0));
        if l < p {
            set_prefix(n, l);
        }
    }
}

/// Extends the prefix to the exact longest common prefix of the node's keys.
/// Only called after structural changes (splits), where it pays off.
///
/// Because the keys are sorted, the common prefix of the first and the last
/// key is the common prefix of all of them.
///
/// # Safety
/// `n` must point to a live, non-empty node satisfying the invariants on
/// [`Node`].
pub(crate) unsafe fn tighten<V>(n: *mut Node<V>) {
    // SAFETY: upheld by the caller, see the function contract.
    unsafe {
        let len = (*n).len as usize;
        debug_assert!(len > 0);
        let l = lcp(key_at(n, 0), key_at(n, len - 1));
        debug_assert!(l >= (*n).prefix_len as usize);
        if l != (*n).prefix_len as usize {
            set_prefix(n, l);
        }
    }
}

/// Re-establishes the prefix/feature invariant for `keys[j]`, which was just
/// written and is correctly ordered w.r.t. its neighbours, all of which
/// already satisfy the invariant.
///
/// A key strictly inside the node lies between two keys that carry the
/// prefix and therefore carries it as well (`isPrefix_of_between` in the Lean
/// development), so only its feature lane needs refreshing. A key at either
/// end may force the prefix to shrink.
///
/// # Safety
/// `n` must point to a live node and `j < len`. The keys must be strictly
/// increasing, and every key other than `keys[j]` must satisfy the prefix and
/// feature invariants on [`Node`].
pub(crate) unsafe fn fix_prefix_at<V>(n: *mut Node<V>, j: usize) {
    // SAFETY: upheld by the caller, see the function contract.
    unsafe {
        let len = (*n).len as usize;
        let p = (*n).prefix_len as usize;
        let kj = key_at(n, j);
        if len == 1 {
            let np = p.min(kj.len());
            set_prefix_len(n, np, kj);
            *feats_ptr(n) = feature(kj, np);
            return;
        }
        if j == 0 || j == len - 1 {
            // At an end the key is not sandwiched between two keys that carry
            // the prefix, so it has to be checked.
            let other = key_at(n, if j == 0 { 1 } else { len - 2 });
            let l = lcp(kj, other);
            if l < p {
                set_prefix(n, l);
                return;
            }
        }
        *feats_ptr(n).add(j) = feature(kj, p);
    }
}

/// Opens a gap at index `i` in `keys`/`feats` and stores `e` there. The
/// feature lane is left for the caller to fill.
///
/// # Safety
/// `n` must point to a live node with `len < B`, and `i <= len`.
#[inline(always)]
unsafe fn open_key_gap<V>(n: *mut Node<V>, i: usize, e: *const Entry<V>) {
    // SAFETY: upheld by the caller, see the function contract.
    unsafe {
        let len = (*n).len as usize;
        debug_assert!(len < B && i <= len);
        let keys = keys_ptr(n);
        ptr::copy(keys.add(i), keys.add(i + 1), len - i);
        *keys.add(i) = e;
        let feats = feats_ptr(n);
        ptr::copy(feats.add(i), feats.add(i + 1), len - i);
        (*n).len = (len + 1) as u16;
    }
}

/// Inserts `e` at index `i` of a leaf with a known feature. The caller
/// guarantees the key carries the node's prefix.
///
/// # Safety
/// `n` must point to a live node with `len < B`, and `i <= len`. For the
/// node invariants to hold afterwards, `e` must sort strictly between its new
/// neighbours, carry the node's prefix, and `feat` must equal
/// `feature(key(e), prefix_len)`.
#[inline(always)]
pub(crate) unsafe fn leaf_insert_key<V>(n: *mut Node<V>, i: usize, e: *const Entry<V>, feat: u32) {
    // SAFETY: upheld by the caller, see the function contract.
    unsafe {
        open_key_gap(n, i, e);
        *feats_ptr(n).add(i) = feat;
    }
}

/// Removes `keys[i]` and its feature from a node of either kind; for an inner
/// node [`inner_remove_slot`] takes care of the rest of the slot. The entry
/// itself is not freed, and the prefix is left as it is: a prefix shared by
/// more keys is still shared by fewer.
///
/// # Safety
/// `n` must point to a live node and `i < len`.
#[inline(always)]
pub(crate) unsafe fn remove_key<V>(n: *mut Node<V>, i: usize) {
    // SAFETY: upheld by the caller, see the function contract.
    unsafe {
        let len = (*n).len as usize;
        debug_assert!(i < len);
        let keys = keys_ptr(n);
        ptr::copy(keys.add(i + 1), keys.add(i), len - i - 1);
        *keys.add(len - 1) = ptr::null();
        let feats = feats_ptr(n);
        ptr::copy(feats.add(i + 1), feats.add(i), len - i - 1);
        *feats.add(len - 1) = PAD;
        (*n).len = (len - 1) as u16;
    }
}

/// Inserts slot `(anchor, child, size)` at index `i` of an inner node and
/// fixes the prefix/feature invariant for it.
///
/// # Safety
/// `inner` must point to a live inner node with `len < B`, and `i <= len`.
/// `anchor` must be a live entry that sorts strictly between the anchors that
/// become its neighbours; the other slots must satisfy the invariants on
/// [`Node`].
pub(crate) unsafe fn inner_insert_slot<V>(
    inner: *mut Inner<V>,
    i: usize,
    anchor: *const Entry<V>,
    child: *const Node<V>,
    size: usize,
) {
    // SAFETY: upheld by the caller, see the function contract.
    unsafe {
        let n = inner as *mut Node<V>;
        let len = (*n).len as usize;
        let children = children_ptr(inner);
        ptr::copy(children.add(i), children.add(i + 1), len - i);
        *children.add(i) = child;
        let sizes = sizes_ptr(inner);
        ptr::copy(sizes.add(i), sizes.add(i + 1), len - i);
        *sizes.add(i) = size;
        open_key_gap(n, i, anchor);
        fix_prefix_at(n, i);
    }
}

/// Removes slot `i` of an inner node (the child itself is not touched).
///
/// # Safety
/// `inner` must point to a live inner node and `i < len`.
pub(crate) unsafe fn inner_remove_slot<V>(inner: *mut Inner<V>, i: usize) {
    // SAFETY: upheld by the caller, see the function contract.
    unsafe {
        let n = inner as *mut Node<V>;
        let len = (*n).len as usize;
        let children = children_ptr(inner);
        ptr::copy(children.add(i + 1), children.add(i), len - i - 1);
        *children.add(len - 1) = ptr::null();
        let sizes = sizes_ptr(inner);
        ptr::copy(sizes.add(i + 1), sizes.add(i), len - i - 1);
        *sizes.add(len - 1) = 0;
        remove_key(n, i);
    }
}

/// Moves `keys[from..]` (with features, and children/sizes for inner nodes)
/// of `src` to the front of the empty node `dst` of the same kind.
///
/// `dst` inherits the prefix of `src`, which stays valid for both halves; the
/// caller tightens it afterwards. The leaf chain is not touched.
///
/// # Safety
/// `src` and `dst` must point to distinct live nodes of the same height,
/// `dst` must be empty and `from <= len(src)`.
pub(crate) unsafe fn move_tail<V>(src: *mut Node<V>, from: usize, dst: *mut Node<V>) {
    // SAFETY: upheld by the caller, see the function contract.
    unsafe {
        let len = (*src).len as usize;
        debug_assert!((*dst).len == 0 && from <= len && (*src).height == (*dst).height);
        let cnt = len - from;
        ptr::copy_nonoverlapping(keys_ptr(src).add(from), keys_ptr(dst), cnt);
        ptr::copy_nonoverlapping(feats_ptr(src).add(from), feats_ptr(dst), cnt);
        for i in from..len {
            *keys_ptr(src).add(i) = ptr::null();
            *feats_ptr(src).add(i) = PAD;
        }
        if (*src).height > 0 {
            let (si, di) = (src as *mut Inner<V>, dst as *mut Inner<V>);
            ptr::copy_nonoverlapping(children_ptr(si).add(from), children_ptr(di), cnt);
            ptr::copy_nonoverlapping(sizes_ptr(si).add(from), sizes_ptr(di), cnt);
            for i in from..len {
                *children_ptr(si).add(i) = ptr::null();
                *sizes_ptr(si).add(i) = 0;
            }
        }
        (*dst).prefix_len = (*src).prefix_len;
        (*dst).tail = (*src).tail;
        (*dst).len = cnt as u16;
        (*src).len = from as u16;
        if from == 0 {
            (*src).prefix_len = 0;
            (*src).tail = [0; TAIL];
        }
    }
}

/// Appends all of `right` to `left` (same kind, combined length `<= B`).
/// `right` is left logically empty; the caller frees it.
///
/// # Safety
/// `left` and `right` must point to distinct live, non-empty nodes of the
/// same height that satisfy the invariants on [`Node`]. Their combined length
/// must be at most `B`, and every key of `left` must be smaller than every
/// key of `right`.
pub(crate) unsafe fn append_node<V>(left: *mut Node<V>, right: *mut Node<V>) {
    // SAFETY: upheld by the caller, see the function contract.
    unsafe {
        let ll = (*left).len as usize;
        let rl = (*right).len as usize;
        debug_assert!(ll > 0 && rl > 0 && ll + rl <= B && (*left).height == (*right).height);
        // The merged prefix must be valid for both halves and across the seam.
        let seam = lcp(key_at(left, ll - 1), key_at(right, 0));
        let p = seam
            .min((*left).prefix_len as usize)
            .min((*right).prefix_len as usize);
        if p != (*left).prefix_len as usize {
            set_prefix(left, p);
        }
        if p != (*right).prefix_len as usize {
            set_prefix(right, p);
        }
        ptr::copy_nonoverlapping(keys_ptr(right), keys_ptr(left).add(ll), rl);
        ptr::copy_nonoverlapping(feats_ptr(right), feats_ptr(left).add(ll), rl);
        if (*left).height > 0 {
            let (li, ri) = (left as *mut Inner<V>, right as *mut Inner<V>);
            ptr::copy_nonoverlapping(children_ptr(ri), children_ptr(li).add(ll), rl);
            ptr::copy_nonoverlapping(sizes_ptr(ri), sizes_ptr(li).add(ll), rl);
        }
        (*left).len = (ll + rl) as u16;
        (*right).len = 0;
    }
}

/// Number of entries stored below `n`.
///
/// # Safety
/// `n` must point to a live node; for an inner node, `sizes[..len]` must be
/// up to date.
pub(crate) unsafe fn subtree_size<V>(n: *const Node<V>) -> usize {
    // SAFETY: upheld by the caller, see the function contract.
    unsafe {
        let len = (*n).len as usize;
        if (*n).height == 0 {
            len
        } else {
            let inner = n as *const Inner<V>;
            (&(*inner).sizes)[..len].iter().sum()
        }
    }
}

/// Where to cut a full node (`n` items) that receives one more item, i.e. how
/// many of the resulting `n + 1` items stay in the left node.
///
/// * `at_back`: the new item is appended at the very end of the whole tree
///   level, so keep the left node full (sequential inserts fill nodes 100%).
/// * `at_front`: the new item goes to the very front of the level. Keep few
///   items on the left, so that descending inserts leave well-filled nodes
///   behind, but enough to give the right node the slack of a merged one
///   (`MERGE_MAX` items). If the right node stayed full, inserting a new
///   minimum and popping it again would split and free a node every time.
/// * otherwise split evenly.
#[inline]
pub(crate) fn split_point(at_front: bool, at_back: bool, n: usize) -> usize {
    if at_back {
        n
    } else if at_front {
        n / 8 + 1
    } else {
        // (n + 1) / 2
        n.div_ceil(2)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    extern crate std;
    use crate::FbTreeMap;
    use std::cell::Cell;
    use std::format;
    use std::vec::Vec;

    std::thread_local! {
        /// How often this thread has looked at the key of an entry. Each time
        /// may be a cache miss, which is what the features are there to avoid.
        pub(super) static KEY_READS: Cell<usize> = const { Cell::new(0) };
    }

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

    #[test]
    fn node_sizes() {
        // The layout the fanout was chosen for (64-bit targets, default fanout).
        if cfg!(all(target_pointer_width = "64", not(fbtree_tiny_nodes))) {
            assert_eq!(core::mem::size_of::<Leaf<u64>>(), 768);
            assert_eq!(core::mem::size_of::<Inner<u64>>(), 1712);
        }
    }

    #[test]
    fn feature_is_padded_big_endian() {
        assert_eq!(feature(b"", 0), 0);
        assert_eq!(feature(b"\x01", 0), 0x0100_0000);
        assert_eq!(feature(b"\x01\x02\x03\x04\x05", 0), 0x0102_0304);
        assert_eq!(feature(b"\x01\x02\x03\x04\x05", 1), 0x0203_0405);
        assert_eq!(feature(b"\x01\x02\x03\x04\x05", 3), 0x0405_0000);
        assert_eq!(feature(b"\x01\x02", 2), 0);
        assert_eq!(feature(b"\x01\x02", 7), 0);
        assert_eq!(feature(b"\xff\xff\xff\xff", 0), PAD);
    }

    #[test]
    fn lcp_matches_naive() {
        let mut rng = Rng(7);
        for _ in 0..if cfg!(miri) { 300 } else { 20_000 } {
            let n = (rng.next() % 40) as usize;
            let a: Vec<u8> = (0..n).map(|_| (rng.next() % 2) as u8).collect();
            let mut b = a.clone();
            b.truncate((rng.next() % 41) as usize);
            if !b.is_empty() && rng.next() % 2 == 0 {
                let i = (rng.next() as usize) % b.len();
                b[i] ^= 1;
            }
            let naive = a.iter().zip(&b).take_while(|(x, y)| x == y).count();
            assert_eq!(lcp(&a, &b), naive);
            assert_eq!(lcp(&b, &a), naive);
        }
    }

    #[test]
    fn count_matches_naive() {
        let mut rng = Rng(11);
        for _ in 0..if cfg!(miri) { 100 } else { 20_000 } {
            let mut feats = [PAD; LANES];
            let n = (rng.next() as usize) % (LANES + 1);
            let pool = [0u32, 1, 2, 0x7fff_ffff, 0x8000_0000, 0x8000_0001, PAD - 1, PAD];
            for f in feats.iter_mut().take(n) {
                *f = pool[(rng.next() % 8) as usize];
            }
            let f = pool[(rng.next() % 8) as usize];
            let lt = feats.iter().filter(|&&x| x < f).count();
            let le = feats.iter().filter(|&&x| x <= f).count();
            assert_eq!(count_features(&feats, f), (lt, le));
        }
    }

    /// A key whose length does not fit the `u32` of the entry must be refused.
    /// Storing a truncated length would free the entry with the wrong layout.
    #[test]
    #[cfg(target_pointer_width = "64")]
    #[cfg_attr(miri, ignore = "Miri really allocates the 4 GiB")]
    #[should_panic(expected = "key too large")]
    fn oversized_key_is_refused() {
        // Zeroed pages are reserved, not touched, and the check reads no key.
        let key = std::vec![0u8; u32::MAX as usize + 1];
        Entry::new(&key, ());
    }

    /// Finding a key must not read many others on the way, even if all of them
    /// share a long prefix. A lookup that ignores the hint for the next node, or
    /// nodes that do not know the prefix of their keys, still give the right
    /// answer, only several times slower.
    #[test]
    fn searches_read_few_keys() {
        let n = if cfg!(miri) { 80 } else { 20_000 };
        let keys: Vec<_> = (0..n)
            .map(|i| format!("https://example.com/users/{:06}/profile", i * 7919 % n))
            .collect();
        let m: FbTreeMap<()> = keys.iter().map(|k| (k, ())).collect();
        let reads_per_key = |search: &dyn Fn(&[u8]) -> bool| {
            KEY_READS.set(0);
            assert!(keys.iter().all(|k| search(k.as_bytes())));
            KEY_READS.get() as f64 / n as f64
        };
        let get = reads_per_key(&|k| m.get(k).is_some());
        let rank = reads_per_key(&|k| m.rank(k).is_ok());
        // The key itself, and on average one other that has the same feature.
        assert!(get < 3.0, "{get} keys read per get");
        assert!(rank < 3.0, "{rank} keys read per rank");
    }

    /// Counting the entries of an iterator, taking the one at either end or moving
    /// ahead must not look at the entries in between.
    #[test]
    fn iterators_do_not_read_what_they_leave_out() {
        let n = 10 * B;
        let mut m: FbTreeMap<usize> = (0..n).map(|i| (i.to_be_bytes(), i)).collect();
        KEY_READS.set(0);
        assert_eq!(m.iter().count(), n);
        assert_eq!(m.iter_mut().count(), n);
        assert_eq!(KEY_READS.get(), 0);
        // The entry that is returned, and no other.
        assert_eq!(m.iter().last().map(|(_, v)| *v), Some(n - 1));
        assert_eq!(m.iter().nth(n - 2).map(|(_, v)| *v), Some(n - 2));
        assert_eq!(m.iter_mut().last().map(|(_, v)| *v), Some(n - 1));
        assert_eq!(m.iter_mut().nth(n - 2).map(|(_, v)| *v), Some(n - 2));
        assert_eq!(m.iter().nth_back(n - 2).map(|(_, v)| *v), Some(1));
        assert_eq!(m.iter_mut().nth_back(n - 2).map(|(_, v)| *v), Some(1));
        assert_eq!(KEY_READS.get(), 6);
        // The iterators in key order know where their extremes are.
        assert_eq!(m.iter().min().map(|(_, v)| *v), Some(0));
        assert_eq!(m.iter().max().map(|(_, v)| *v), Some(n - 1));
        assert_eq!(m.iter_mut().min().map(|(_, v)| *v), Some(0));
        assert_eq!(m.iter_mut().max().map(|(_, v)| *v), Some(n - 1));
        assert_eq!(m.keys().min(), Some(&0usize.to_be_bytes()[..]));
        assert_eq!(m.keys().max(), Some(&(n - 1).to_be_bytes()[..]));
        assert_eq!(KEY_READS.get(), 12);
    }

    /// The XOR trick of `child_hint` against the byte-wise definition
    /// (proved in Lean as `xor_clz_eq_lcp`).
    #[test]
    fn xor_trick_counts_equal_leading_bytes() {
        let mut rng = Rng(13);
        for _ in 0..if cfg!(miri) { 500 } else { 200_000 } {
            let a = (rng.next() as u32).to_be_bytes();
            let mut b = a;
            for byte in b.iter_mut().skip((rng.next() % 5) as usize) {
                if rng.next() % 2 == 0 {
                    *byte = rng.next() as u8;
                }
            }
            let x = u32::from_be_bytes(a) ^ u32::from_be_bytes(b);
            let same = if x == 0 {
                4
            } else {
                (x.leading_zeros() / 8) as usize
            };
            assert_eq!(same, a.iter().zip(&b).take_while(|(p, q)| p == q).count());
        }
    }
}
