//! [`FbTreeMap`]: the tree itself.
//!
//! This module owns everything that spans more than one node: descending from
//! the root, splitting on insert, merging on removal, growing and collapsing
//! the root, the leaf chain, and rank arithmetic over subtree sizes. The
//! per-node work (feature search, shifting keys, prefix maintenance) lives in
//! [`crate::node`].
//!
//! Tree-level invariants, on top of the per-node ones documented on
//! [`Node`]:
//!
//! * all leaves are at the same depth, and `height` counts levels above the
//!   leaves;
//! * `keys[i]` of an inner node is the greatest entry in the subtree of
//!   `children[i]` (its *anchor*), and `sizes[i]` is the number of entries in
//!   that subtree;
//! * no node reachable from the root is empty, and an inner root has at least
//!   two children;
//! * `head` / `tail` are the first / last leaf, and following `next` from
//!   `head` visits every leaf in key order.
//!
//! `check_invariants` (in `debug.rs`) verifies all of them.

use alloc::boxed::Box;
use core::cmp::Ordering;
use core::fmt;
use core::marker::PhantomData;
use core::ops::{Bound, RangeBounds};
use core::{mem, ptr};

use crate::iter::{IntoIter, Iter, IterMut, Keys, RawRange, Values, ValuesMut};
use crate::node::*;

/// An ordered map from byte-string keys to values of type `V`, implemented as
/// a Feature B+ tree.
///
/// Keys are ordered lexicographically as unsigned bytes (the order of
/// `<[u8] as Ord>`). Besides the usual ordered-map operations the tree keeps
/// subtree sizes, so *rank* queries ([`rank`](Self::rank),
/// [`get_by_rank`](Self::get_by_rank), [`range_by_rank`](Self::range_by_rank))
/// run in `O(log n)`.
///
/// Keys may be at most `u32::MAX` bytes long.
///
/// # Examples
///
/// ```
/// use feature_btree::FbTreeMap;
///
/// let mut m = FbTreeMap::new();
/// m.insert(b"carol", 3);
/// m.insert(b"alice", 1);
/// m.insert(b"bob", 2);
///
/// assert_eq!(m.get(b"bob"), Some(&2));
/// assert_eq!(m.rank(b"bob"), Ok(1));
/// assert_eq!(m.get_by_rank(2), Some((&b"carol"[..], &3)));
/// let keys: Vec<&[u8]> = m.keys().collect();
/// assert_eq!(keys, [&b"alice"[..], b"bob", b"carol"]);
/// ```
pub struct FbTreeMap<V> {
    /// Null iff the map is empty.
    pub(crate) root: *mut Node<V>,
    pub(crate) len: usize,
    /// First / last leaf of the doubly linked leaf chain (null iff empty).
    pub(crate) head: *mut Leaf<V>,
    pub(crate) tail: *mut Leaf<V>,
    _marker: PhantomData<Box<(Box<[u8]>, V)>>,
}

// SAFETY: the map owns all of its nodes and entries exclusively; it is a
// plain container of `V` and of byte buffers.
unsafe impl<V: Send> Send for FbTreeMap<V> {}
// SAFETY: shared access only hands out `&V` and `&[u8]`.
unsafe impl<V: Sync> Sync for FbTreeMap<V> {}

/// Outcome of inserting into a subtree.
enum Ins<V> {
    /// The key was already present; carries the value that was replaced.
    Replaced(V),
    /// The key was added and the subtree root did not split.
    Inserted,
    /// The key was added and the subtree root split; carries the new right
    /// sibling, which the parent has to link in.
    Split(*mut Node<V>),
}

/// What a removal is looking for.
#[derive(Clone, Copy)]
enum Target<'a> {
    /// A key, plus the search hint for the current node.
    Key(&'a [u8], usize),
    /// The smallest entry: descend along the leftmost spine, no comparisons.
    First,
    /// The greatest entry: descend along the rightmost spine, no comparisons.
    Last,
}

/// A position in the leaf chain together with its rank.
pub(crate) struct Pos<V> {
    /// The leaf holding the position (null iff the map is empty).
    pub(crate) leaf: *mut Leaf<V>,
    /// Index within `leaf`; equal to the leaf's length for a position one
    /// past its last entry.
    pub(crate) idx: usize,
    /// Number of entries before the position.
    pub(crate) rank: usize,
    /// `true` iff an entry sits at the position and it is the one that was
    /// asked for (the key for `seek`, the rank for `seek_rank`).
    pub(crate) eq: bool,
}

/// Formats a key like a byte-string literal without the `b` prefix.
pub(crate) struct KeyFmt<'a>(pub(crate) &'a [u8]);

impl fmt::Debug for KeyFmt<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "\"{}\"", self.0.escape_ascii())
    }
}

/// Compares `a` with `b` and also returns their common prefix length.
#[inline]
fn cmp_lcp(a: &[u8], b: &[u8]) -> (Ordering, usize) {
    let l = lcp(a, b);
    let ord = if l < a.len() && l < b.len() {
        a[l].cmp(&b[l])
    } else {
        a.len().cmp(&b.len())
    };
    (ord, l)
}

impl<V> FbTreeMap<V> {
    /// Creates an empty map. Does not allocate.
    pub const fn new() -> Self {
        FbTreeMap {
            root: ptr::null_mut(),
            len: 0,
            head: ptr::null_mut(),
            tail: ptr::null_mut(),
            _marker: PhantomData,
        }
    }

    /// Number of entries.
    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    /// `true` if the map holds no entries.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Height of the tree: 0 for an empty map, 1 for a single leaf.
    pub fn height(&self) -> usize {
        if self.root.is_null() {
            0
        } else {
            // SAFETY: a non-null root is a live node.
            unsafe { (*self.root).height as usize + 1 }
        }
    }

    /// Removes all entries.
    pub fn clear(&mut self) {
        let root = mem::replace(&mut self.root, ptr::null_mut());
        self.len = 0;
        self.head = ptr::null_mut();
        self.tail = ptr::null_mut();
        if !root.is_null() {
            // SAFETY: the subtree was just detached and is exclusively owned.
            unsafe { free_subtree(root) };
        }
    }

    // -----------------------------------------------------------------
    // Point lookups
    // -----------------------------------------------------------------

    /// The entry stored for `key`, or null.
    #[inline]
    fn find(&self, key: &[u8]) -> *mut Entry<V> {
        let mut n = self.root;
        if n.is_null() {
            return ptr::null_mut();
        }
        let mut q = 0;
        // SAFETY: all nodes reachable from the root are live and satisfy the
        // node invariants; `q` is a valid hint by `child_hint`'s contract.
        unsafe {
            loop {
                let fd = search(n, key, q);
                if fd.eq {
                    // Anchors point at the entry itself, so a hit in an inner
                    // node ends the lookup without touching the leaf.
                    return *(*n).keys.get_unchecked(fd.idx);
                }
                if (*n).height == 0 || fd.idx == (*n).len as usize {
                    return ptr::null_mut();
                }
                q = child_hint(n, &fd, fd.idx, key, q);
                n = *(*(n as *mut Inner<V>)).children.get_unchecked(fd.idx);
            }
        }
    }

    /// Returns a reference to the value stored for `key`.
    #[inline]
    pub fn get(&self, key: &[u8]) -> Option<&V> {
        let e = self.find(key);
        // SAFETY: a non-null result is a live entry owned by `self`.
        if e.is_null() {
            None
        } else {
            Some(unsafe { &(*e).value })
        }
    }

    /// Returns a mutable reference to the value stored for `key`.
    #[inline]
    pub fn get_mut(&mut self, key: &[u8]) -> Option<&mut V> {
        let e = self.find(key);
        // SAFETY: as in `get`; `&mut self` guarantees uniqueness.
        if e.is_null() {
            None
        } else {
            Some(unsafe { &mut (*e).value })
        }
    }

    /// Returns the stored key and value for `key`.
    pub fn get_key_value(&self, key: &[u8]) -> Option<(&[u8], &V)> {
        let e = self.find(key);
        // SAFETY: as in `get`.
        if e.is_null() {
            None
        } else {
            Some(unsafe { (Entry::key(e), &(*e).value) })
        }
    }

    /// `true` if the map contains `key`.
    #[inline]
    pub fn contains_key(&self, key: &[u8]) -> bool {
        !self.find(key).is_null()
    }

    /// The smallest key and its value.
    pub fn first_key_value(&self) -> Option<(&[u8], &V)> {
        if self.head.is_null() {
            return None;
        }
        // SAFETY: a non-null head is a live, non-empty leaf.
        unsafe {
            let e = (*self.head).base.keys[0];
            Some((Entry::key(e), &(*e).value))
        }
    }

    /// The greatest key and its value.
    pub fn last_key_value(&self) -> Option<(&[u8], &V)> {
        if self.tail.is_null() {
            return None;
        }
        // SAFETY: a non-null tail is a live, non-empty leaf.
        unsafe {
            let e = last_key(self.tail as *const Node<V>);
            Some((Entry::key(e), &(*e).value))
        }
    }

    // -----------------------------------------------------------------
    // Insertion
    // -----------------------------------------------------------------

    /// Inserts `key` with `value`. Returns the previous value if the key was
    /// already present (the stored key is kept).
    ///
    /// # Panics
    /// Panics if `key` is longer than `u32::MAX` bytes.
    pub fn insert(&mut self, key: &[u8], value: V) -> Option<V> {
        // SAFETY: the tree invariants hold on entry and every helper restores
        // them before returning. `Entry::new` may panic, but it is called
        // before anything is allocated or modified.
        unsafe {
            if self.root.is_null() {
                let e = Entry::new(key, value);
                let leaf = new_leaf::<V>();
                let n = leaf as *mut Node<V>;
                set_prefix_len(n, key.len(), key);
                leaf_insert_key(n, 0, e, 0);
                self.root = n;
                self.head = leaf;
                self.tail = leaf;
                self.len = 1;
                return None;
            }
            // Fast path for ascending inserts: one comparison against the
            // current maximum replaces the search at every level.
            let max = Entry::key(last_key(self.tail as *const Node<V>));
            let append = match cmp_lcp(key, max) {
                (Ordering::Greater, l) => Some(l),
                _ => None,
            };
            match self.insert_rec(self.root, key, value, 0, append, true, true) {
                Ins::Replaced(old) => Some(old),
                Ins::Inserted => {
                    self.len += 1;
                    None
                }
                Ins::Split(right) => {
                    let left = self.root;
                    let root = new_inner::<V>((*left).height + 1);
                    let rn = root as *mut Node<V>;
                    inner_insert_slot(root, 0, last_key(left), left, subtree_size(left));
                    inner_insert_slot(root, 1, last_key(right), right, subtree_size(right));
                    tighten(rn);
                    self.root = rn;
                    self.len += 1;
                    None
                }
            }
        }
    }

    /// Inserts into the subtree of `n`.
    ///
    /// `append` is `Some(lcp(key, current maximum))` when `key` is known to
    /// be greater than every key in the tree. `first` / `last` tell whether
    /// `n` lies on the leftmost / rightmost spine.
    ///
    /// # Safety
    /// `n` must be a live, non-empty node of this tree and `q` a valid search
    /// hint for it (see [`search`]). If `append` is `Some`, `n` must lie on
    /// the rightmost spine.
    #[allow(clippy::too_many_arguments)]
    unsafe fn insert_rec(
        &mut self,
        n: *mut Node<V>,
        key: &[u8],
        value: V,
        q: usize,
        append: Option<usize>,
        first: bool,
        last: bool,
    ) -> Ins<V> {
        // SAFETY: `n` is a live node of this tree; see `insert`.
        unsafe {
            let len = (*n).len as usize;
            let fd = match append {
                Some(l) => {
                    // On the rightmost spine the node's last key *is* the
                    // tree maximum, which carries the node prefix. `key`
                    // shares exactly `l` bytes with that maximum and is
                    // greater, so it carries the prefix iff `l >= p`.
                    let p = (*n).prefix_len as usize;
                    let ok = l >= p;
                    Found {
                        idx: len,
                        eq: false,
                        prefix_ok: ok,
                        feat: if ok { feature(key, p) } else { 0 },
                    }
                }
                None => search(n, key, q),
            };
            if fd.eq {
                let e = *(*n).keys.get_unchecked(fd.idx);
                return Ins::Replaced(mem::replace(&mut (*e).value, value));
            }
            if (*n).height == 0 {
                let e = Entry::new(key, value);
                return self.leaf_insert(n as *mut Leaf<V>, &fd, e, first, last);
            }
            let inner = n as *mut Inner<V>;
            let new_max = fd.idx == len;
            let i = if new_max { len - 1 } else { fd.idx };
            let hint = if append.is_some() {
                0
            } else {
                child_hint(n, &fd, i, key, q)
            };
            let child = (*inner).children[i];
            let (cf, cl) = (first && i == 0, last && i + 1 == len);
            match self.insert_rec(child, key, value, hint, append, cf, cl) {
                Ins::Replaced(old) => Ins::Replaced(old),
                Ins::Inserted => {
                    (*inner).sizes[i] += 1;
                    if new_max {
                        // The new key became the greatest of child `i`.
                        (*n).keys[i] = last_key(child);
                        if fd.prefix_ok {
                            (*n).feats[i] = fd.feat;
                        } else {
                            fix_prefix_at(n, i);
                        }
                    }
                    Ins::Inserted
                }
                Ins::Split(right) => self.inner_absorb_split(inner, i, right, cf, cl),
            }
        }
    }

    /// Inserts entry `e` at `fd.idx` of `leaf`, splitting it if it is full.
    ///
    /// # Safety
    /// `leaf` must be a live leaf of this tree and `e` a live entry not yet
    /// in the tree. `fd` must describe where the key of `e` belongs in
    /// `leaf`, as [`search`] would report it, with `fd.eq == false`.
    unsafe fn leaf_insert(
        &mut self,
        leaf: *mut Leaf<V>,
        fd: &Found,
        e: *mut Entry<V>,
        first: bool,
        last: bool,
    ) -> Ins<V> {
        // SAFETY: `leaf` is a live leaf of this tree, `e` a fresh entry.
        unsafe {
            let n = leaf as *mut Node<V>;
            let len = (*n).len as usize;
            let idx = fd.idx;
            if len < B {
                if fd.prefix_ok {
                    leaf_insert_key(n, idx, e, fd.feat);
                } else {
                    shrink_prefix_for(n, Entry::key(e));
                    leaf_insert_key(n, idx, e, feature(Entry::key(e), (*n).prefix_len as usize));
                }
                return Ins::Inserted;
            }
            let s = split_point(first && idx == 0, last && idx == len, len);
            let right = new_leaf::<V>();
            let rn = right as *mut Node<V>;
            let (target, pos) = if idx < s {
                move_tail(n, s - 1, rn);
                (n, idx)
            } else {
                move_tail(n, s, rn);
                (rn, idx - s)
            };
            let key = Entry::key(e);
            if (*target).len == 0 {
                set_prefix_len(target, key.len(), key);
            } else if !fd.prefix_ok {
                shrink_prefix_for(target, key);
            }
            leaf_insert_key(target, pos, e, feature(key, (*target).prefix_len as usize));
            tighten(n);
            tighten(rn);
            // Link `right` after `leaf`.
            let next = (*leaf).next;
            (*right).prev = leaf;
            (*right).next = next;
            (*leaf).next = right;
            if next.is_null() {
                self.tail = right;
            } else {
                (*next).prev = right;
            }
            Ins::Split(rn)
        }
    }

    /// Child `i` of `inner` has split into itself and `right` (after gaining
    /// one entry). Updates slot `i`, inserts the slot for `right` and splits
    /// `inner` if it overflows.
    ///
    /// # Safety
    /// `inner` must be a live inner node of this tree with `i < len`, and
    /// `right` the node just split off `children[i]`, not yet linked into any
    /// parent. `sizes[i]` must still hold the size from before the insert.
    unsafe fn inner_absorb_split(
        &mut self,
        inner: *mut Inner<V>,
        i: usize,
        right: *mut Node<V>,
        at_front: bool,
        at_back: bool,
    ) -> Ins<V> {
        // SAFETY: `inner` is a live inner node, `right` a fresh sibling of
        // `children[i]`.
        unsafe {
            let n = inner as *mut Node<V>;
            let len = (*n).len as usize;
            let child = (*inner).children[i];
            let rsize = subtree_size(right);
            (*inner).sizes[i] = (*inner).sizes[i] + 1 - rsize;
            let la = last_key(child);
            if (*n).keys[i] != la {
                (*n).keys[i] = la;
                fix_prefix_at(n, i);
            }
            let ra = last_key(right);
            let pos = i + 1;
            if len < B {
                inner_insert_slot(inner, pos, ra, right, rsize);
                return Ins::Inserted;
            }
            let s = split_point(at_front, at_back, len);
            let new = new_inner::<V>((*n).height);
            let nn = new as *mut Node<V>;
            if pos < s {
                move_tail(n, s - 1, nn);
                inner_insert_slot(inner, pos, ra, right, rsize);
            } else {
                move_tail(n, s, nn);
                inner_insert_slot(new, pos - s, ra, right, rsize);
            }
            tighten(n);
            tighten(nn);
            Ins::Split(nn)
        }
    }

    // -----------------------------------------------------------------
    // Removal
    // -----------------------------------------------------------------

    /// Removes `key`, returning its value if it was present.
    pub fn remove(&mut self, key: &[u8]) -> Option<V> {
        let e = self.remove_target(Target::Key(key, 0));
        // SAFETY: a non-null result is a detached entry we now own.
        if e.is_null() {
            None
        } else {
            Some(unsafe { Entry::free(e) })
        }
    }

    /// Removes `key`, returning the stored key and value if it was present.
    pub fn remove_entry(&mut self, key: &[u8]) -> Option<(Box<[u8]>, V)> {
        let e = self.remove_target(Target::Key(key, 0));
        // SAFETY: as in `remove`.
        if e.is_null() {
            None
        } else {
            Some(unsafe { Entry::into_parts(e) })
        }
    }

    /// Removes and returns the entry with the smallest key.
    pub fn pop_first(&mut self) -> Option<(Box<[u8]>, V)> {
        let e = self.remove_target(Target::First);
        // SAFETY: as in `remove`.
        if e.is_null() {
            None
        } else {
            Some(unsafe { Entry::into_parts(e) })
        }
    }

    /// Removes and returns the entry with the greatest key.
    pub fn pop_last(&mut self) -> Option<(Box<[u8]>, V)> {
        let e = self.remove_target(Target::Last);
        // SAFETY: as in `remove`.
        if e.is_null() {
            None
        } else {
            Some(unsafe { Entry::into_parts(e) })
        }
    }

    /// Detaches the targeted entry from the tree and returns it (null if
    /// there is none).
    fn remove_target(&mut self, t: Target<'_>) -> *mut Entry<V> {
        if self.root.is_null() {
            return ptr::null_mut();
        }
        // SAFETY: the tree invariants hold on entry; `remove_rec` restores
        // them below the root and the loop restores them at the root.
        unsafe {
            let e = self.remove_rec(self.root, t);
            if e.is_null() {
                return e;
            }
            self.len -= 1;
            loop {
                let r = self.root;
                if (*r).len == 0 {
                    if (*r).height == 0 {
                        self.head = ptr::null_mut();
                        self.tail = ptr::null_mut();
                    }
                    free_node(r);
                    self.root = ptr::null_mut();
                    break;
                }
                if (*r).height > 0 && (*r).len == 1 {
                    self.root = (*(r as *mut Inner<V>)).children[0];
                    free_node(r);
                    continue;
                }
                break;
            }
            e
        }
    }

    /// Detaches the targeted entry from the subtree of `n` and returns it
    /// (null if it is not there). The node `n` itself may be left empty or
    /// underfull; repairing that is the job of the caller ([`Self::fixup`]
    /// for inner nodes, [`Self::remove_target`] for the root).
    ///
    /// # Safety
    /// `n` must be a live, non-empty node of this tree; for `Target::Key` the
    /// hint must be valid for `n`.
    unsafe fn remove_rec(&mut self, n: *mut Node<V>, t: Target<'_>) -> *mut Entry<V> {
        // SAFETY: `n` is a live, non-empty node of this tree.
        unsafe {
            let len = (*n).len as usize;
            let leaf = (*n).height == 0;
            let (idx, next) = match t {
                Target::Key(key, q) => {
                    let fd = search(n, key, q);
                    if leaf {
                        if !fd.eq {
                            return ptr::null_mut();
                        }
                        (fd.idx, t)
                    } else {
                        if fd.idx == len {
                            return ptr::null_mut();
                        }
                        (fd.idx, Target::Key(key, child_hint(n, &fd, fd.idx, key, q)))
                    }
                }
                Target::First => (0, t),
                Target::Last => (len - 1, t),
            };
            if leaf {
                let e = (*n).keys[idx];
                leaf_remove_key(n, idx);
                return e;
            }
            let inner = n as *mut Inner<V>;
            let e = self.remove_rec((*inner).children[idx], next);
            if !e.is_null() {
                (*inner).sizes[idx] -= 1;
                self.fixup(inner, idx, e);
            }
            e
        }
    }

    /// Restores the invariants of `inner` after `removed` was taken out of
    /// the subtree of child `i`.
    ///
    /// In order of preference: free the child if it became empty; merge it
    /// into its left sibling, or its right sibling into it, if it fell below
    /// `MIN_FILL` and the result fits in `MERGE_MAX`; otherwise only refresh
    /// the anchor when the removed entry was the child's maximum. Keys are
    /// never redistributed between siblings.
    ///
    /// # Safety
    /// `inner` must be a live inner node of this tree with `i < len`, whose
    /// `sizes[i]` has already been decremented. `removed` must be the entry
    /// just detached from the subtree of `children[i]`, still allocated (it
    /// is only compared by address, never dereferenced).
    unsafe fn fixup(&mut self, inner: *mut Inner<V>, i: usize, removed: *mut Entry<V>) {
        // SAFETY: `inner` is a live inner node; `removed` is still allocated,
        // so comparing anchors against it is meaningful.
        unsafe {
            let n = inner as *mut Node<V>;
            let len = (*n).len as usize;
            let c = (*inner).children[i];
            let clen = (*c).len as usize;
            if clen == 0 {
                self.release_node(c);
                inner_remove_slot(inner, i);
                return;
            }
            if clen < MIN_FILL {
                if i > 0 {
                    let l = (*inner).children[i - 1];
                    if (*l).len as usize + clen <= MERGE_MAX {
                        append_node(l, c);
                        self.release_node(c);
                        (*inner).sizes[i - 1] += (*inner).sizes[i];
                        // The merged node's maximum lies between the two old
                        // anchors, so it carries the prefix.
                        if (*n).keys[i] != removed {
                            (*n).keys[i - 1] = (*n).keys[i];
                            (*n).feats[i - 1] = (*n).feats[i];
                        } else {
                            let a = last_key(l);
                            (*n).keys[i - 1] = a;
                            (*n).feats[i - 1] = feature(Entry::key(a), (*n).prefix_len as usize);
                        }
                        inner_remove_slot(inner, i);
                        return;
                    }
                }
                if i + 1 < len {
                    let r = (*inner).children[i + 1];
                    if clen + (*r).len as usize <= MERGE_MAX {
                        append_node(c, r);
                        self.release_node(r);
                        (*inner).sizes[i] += (*inner).sizes[i + 1];
                        (*n).keys[i] = (*n).keys[i + 1];
                        (*n).feats[i] = (*n).feats[i + 1];
                        inner_remove_slot(inner, i + 1);
                        return;
                    }
                }
            }
            if (*n).keys[i] == removed {
                (*n).keys[i] = last_key(c);
                fix_prefix_at(n, i);
            }
        }
    }

    /// Frees an emptied node, unlinking it from the leaf chain if needed.
    ///
    /// # Safety
    /// `n` must be a live node of this tree that holds no entries or children
    /// any more; the caller must drop its slot from the parent.
    unsafe fn release_node(&mut self, n: *mut Node<V>) {
        // SAFETY: `n` is a live node no longer referenced by its parent.
        unsafe {
            if (*n).height == 0 {
                let leaf = n as *mut Leaf<V>;
                let (prev, next) = ((*leaf).prev, (*leaf).next);
                if prev.is_null() {
                    self.head = next;
                } else {
                    (*prev).next = next;
                }
                if next.is_null() {
                    self.tail = prev;
                } else {
                    (*next).prev = prev;
                }
            }
            free_node(n);
        }
    }

    // -----------------------------------------------------------------
    // Rank queries
    // -----------------------------------------------------------------

    /// Position of the first entry whose key is `>= key`.
    pub(crate) fn seek(&self, key: &[u8]) -> Pos<V> {
        let mut n = self.root;
        if n.is_null() {
            return Pos {
                leaf: ptr::null_mut(),
                idx: 0,
                rank: 0,
                eq: false,
            };
        }
        let mut q = 0;
        let mut rank = 0;
        // SAFETY: as in `find`.
        unsafe {
            loop {
                let fd = search(n, key, q);
                if (*n).height == 0 {
                    return Pos {
                        leaf: n as *mut Leaf<V>,
                        idx: fd.idx,
                        rank: rank + fd.idx,
                        eq: fd.eq,
                    };
                }
                if fd.idx == (*n).len as usize {
                    return self.end_pos();
                }
                let inner = n as *mut Inner<V>;
                rank += (&(*inner).sizes)[..fd.idx].iter().sum::<usize>();
                q = child_hint(n, &fd, fd.idx, key, q);
                n = (*inner).children[fd.idx];
            }
        }
    }

    /// The one-past-the-end position.
    pub(crate) fn end_pos(&self) -> Pos<V> {
        let idx = if self.tail.is_null() {
            0
        } else {
            // SAFETY: a non-null tail is a live leaf.
            unsafe { (*self.tail).base.len as usize }
        };
        Pos {
            leaf: self.tail,
            idx,
            rank: self.len,
            eq: false,
        }
    }

    /// Position of the entry with rank `r` (`r <= len`).
    pub(crate) fn seek_rank(&self, r: usize) -> Pos<V> {
        if r >= self.len {
            return self.end_pos();
        }
        let mut n = self.root;
        let mut rem = r;
        // SAFETY: `r < len`, so the root is non-null and the size invariant
        // guarantees the loop finds a child at every level.
        unsafe {
            while (*n).height > 0 {
                let inner = n as *mut Inner<V>;
                let mut i = 0;
                loop {
                    let s = *(*inner).sizes.get_unchecked(i);
                    if rem < s {
                        break;
                    }
                    rem -= s;
                    i += 1;
                }
                n = *(*inner).children.get_unchecked(i);
            }
        }
        Pos {
            leaf: n as *mut Leaf<V>,
            idx: rem,
            rank: r,
            eq: true,
        }
    }

    /// Rank of `key`, i.e. the number of keys strictly smaller than it.
    ///
    /// Returns `Ok(rank)` if the key is present and `Err(rank)` (the rank it
    /// would get if inserted) otherwise, like `slice::binary_search`.
    pub fn rank(&self, key: &[u8]) -> Result<usize, usize> {
        let pos = self.seek(key);
        if pos.eq {
            Ok(pos.rank)
        } else {
            Err(pos.rank)
        }
    }

    /// The entry with the given rank (0 is the smallest key).
    pub fn get_by_rank(&self, rank: usize) -> Option<(&[u8], &V)> {
        if rank >= self.len {
            return None;
        }
        let pos = self.seek_rank(rank);
        // SAFETY: `rank < len`, so `pos` addresses a live entry.
        unsafe {
            let e = (*pos.leaf).base.keys[pos.idx];
            Some((Entry::key(e), &(*e).value))
        }
    }

    // -----------------------------------------------------------------
    // Iteration
    // -----------------------------------------------------------------

    /// Cursor pair over the entries with ranks `start..end`
    /// (`start <= end <= len`).
    pub(crate) fn raw_range(&self, start: usize, end: usize) -> RawRange<V> {
        debug_assert!(start <= end && end <= self.len);
        if start == end {
            return RawRange::empty();
        }
        let f = self.seek_rank(start);
        let b = self.seek_rank(end);
        RawRange {
            front: f.leaf,
            front_idx: f.idx,
            back: b.leaf,
            back_idx: b.idx,
            remaining: end - start,
        }
    }

    /// Cursor pair over all entries, without descending the tree.
    fn raw_all(&self) -> RawRange<V> {
        if self.len == 0 {
            return RawRange::empty();
        }
        let e = self.end_pos();
        RawRange {
            front: self.head,
            front_idx: 0,
            back: e.leaf,
            back_idx: e.idx,
            remaining: self.len,
        }
    }

    /// Iterates over all entries in ascending key order.
    pub fn iter(&self) -> Iter<'_, V> {
        Iter::new(self.raw_all())
    }

    /// Iterates over all entries in ascending key order, with mutable values.
    pub fn iter_mut(&mut self) -> IterMut<'_, V> {
        IterMut::new(self.raw_all())
    }

    /// Iterates over the keys in ascending order.
    pub fn keys(&self) -> Keys<'_, V> {
        Keys(self.iter())
    }

    /// Iterates over the values in ascending key order.
    pub fn values(&self) -> Values<'_, V> {
        Values(self.iter())
    }

    /// Iterates over the values in ascending key order, mutably.
    pub fn values_mut(&mut self) -> ValuesMut<'_, V> {
        ValuesMut(self.iter_mut())
    }

    /// Translates a key range into the half-open rank range `start..end` it
    /// covers. An inverted range comes back empty (`end == start`).
    fn key_range_ranks<K, R>(&self, range: &R) -> (usize, usize)
    where
        K: AsRef<[u8]> + ?Sized,
        R: RangeBounds<K>,
    {
        let start = match range.start_bound() {
            Bound::Unbounded => 0,
            Bound::Included(k) => self.seek(k.as_ref()).rank,
            Bound::Excluded(k) => {
                let p = self.seek(k.as_ref());
                p.rank + p.eq as usize
            }
        };
        let end = match range.end_bound() {
            Bound::Unbounded => self.len,
            Bound::Excluded(k) => self.seek(k.as_ref()).rank,
            Bound::Included(k) => {
                let p = self.seek(k.as_ref());
                p.rank + p.eq as usize
            }
        };
        (start, end.max(start))
    }

    /// Iterates over the entries whose keys fall in `range`, in ascending
    /// order. An inverted range yields nothing.
    ///
    /// ```
    /// use feature_btree::FbTreeMap;
    /// let m: FbTreeMap<u32> = [("a", 1), ("b", 2), ("c", 3)].into_iter().collect();
    /// let got: Vec<_> = m.range("b"..).map(|(k, v)| (k, *v)).collect();
    /// assert_eq!(got, [(&b"b"[..], 2), (b"c", 3)]);
    /// ```
    pub fn range<K, R>(&self, range: R) -> Iter<'_, V>
    where
        K: AsRef<[u8]> + ?Sized,
        R: RangeBounds<K>,
    {
        let (s, e) = self.key_range_ranks(&range);
        Iter::new(self.raw_range(s, e))
    }

    /// Like [`range`](Self::range) with mutable values.
    pub fn range_mut<K, R>(&mut self, range: R) -> IterMut<'_, V>
    where
        K: AsRef<[u8]> + ?Sized,
        R: RangeBounds<K>,
    {
        let (s, e) = self.key_range_ranks(&range);
        IterMut::new(self.raw_range(s, e))
    }

    /// Iterates over the entries whose ranks fall in `range` (clamped to
    /// `0..len`), in ascending order.
    pub fn range_by_rank<R: RangeBounds<usize>>(&self, range: R) -> Iter<'_, V> {
        let start = match range.start_bound() {
            Bound::Unbounded => 0,
            Bound::Included(&s) => s,
            Bound::Excluded(&s) => s.saturating_add(1),
        }
        .min(self.len);
        let end = match range.end_bound() {
            Bound::Unbounded => self.len,
            Bound::Excluded(&e) => e,
            Bound::Included(&e) => e.saturating_add(1),
        }
        .min(self.len)
        .max(start);
        Iter::new(self.raw_range(start, end))
    }
}

/// Frees a whole subtree including its entries.
///
/// # Safety
/// `n` must be the root of a subtree of live nodes and entries that nothing
/// else references.
pub(crate) unsafe fn free_subtree<V>(n: *mut Node<V>) {
    // SAFETY: the caller owns the subtree exclusively.
    unsafe {
        let len = (*n).len as usize;
        if (*n).height == 0 {
            for i in 0..len {
                drop(Entry::free((*n).keys[i]));
            }
        } else {
            let inner = n as *mut Inner<V>;
            for i in 0..len {
                free_subtree((*inner).children[i]);
            }
        }
        free_node(n);
    }
}

/// Frees the nodes of a subtree but not the entries. Used by the owning
/// iterator, which frees the entries one by one as it yields them.
///
/// # Safety
/// `n` must be the root of a subtree of live nodes that nothing else
/// references. The entries are not dereferenced and may already be freed.
pub(crate) unsafe fn free_nodes_only<V>(n: *mut Node<V>) {
    // SAFETY: the caller owns the subtree exclusively.
    unsafe {
        if (*n).height > 0 {
            let inner = n as *mut Inner<V>;
            for i in 0..(*n).len as usize {
                free_nodes_only((*inner).children[i]);
            }
        }
        free_node(n);
    }
}

impl<V> Drop for FbTreeMap<V> {
    fn drop(&mut self) {
        self.clear();
    }
}

impl<V> Default for FbTreeMap<V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<V: Clone> Clone for FbTreeMap<V> {
    fn clone(&self) -> Self {
        let mut m = Self::new();
        for (k, v) in self.iter() {
            m.insert(k, v.clone());
        }
        m
    }
}

impl<V: fmt::Debug> fmt::Debug for FbTreeMap<V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map()
            .entries(self.iter().map(|(k, v)| (KeyFmt(k), v)))
            .finish()
    }
}

impl<V: PartialEq> PartialEq for FbTreeMap<V> {
    fn eq(&self, other: &Self) -> bool {
        self.len == other.len && self.iter().eq(other.iter())
    }
}

impl<V: Eq> Eq for FbTreeMap<V> {}

impl<K: AsRef<[u8]>, V> Extend<(K, V)> for FbTreeMap<V> {
    fn extend<I: IntoIterator<Item = (K, V)>>(&mut self, iter: I) {
        for (k, v) in iter {
            self.insert(k.as_ref(), v);
        }
    }
}

impl<K: AsRef<[u8]>, V> FromIterator<(K, V)> for FbTreeMap<V> {
    fn from_iter<I: IntoIterator<Item = (K, V)>>(iter: I) -> Self {
        let mut m = Self::new();
        m.extend(iter);
        m
    }
}

impl<'a, V> IntoIterator for &'a FbTreeMap<V> {
    type Item = (&'a [u8], &'a V);
    type IntoIter = Iter<'a, V>;
    fn into_iter(self) -> Iter<'a, V> {
        self.iter()
    }
}

impl<'a, V> IntoIterator for &'a mut FbTreeMap<V> {
    type Item = (&'a [u8], &'a mut V);
    type IntoIter = IterMut<'a, V>;
    fn into_iter(self) -> IterMut<'a, V> {
        self.iter_mut()
    }
}

impl<V> IntoIterator for FbTreeMap<V> {
    type Item = (Box<[u8]>, V);
    type IntoIter = IntoIter<V>;
    fn into_iter(self) -> IntoIter<V> {
        let raw = self.raw_all();
        let root = self.root;
        mem::forget(self);
        IntoIter::new(root, raw)
    }
}
