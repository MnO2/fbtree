//! Iterators over [`FbTreeMap`](crate::FbTreeMap).

use alloc::boxed::Box;
use core::iter::FusedIterator;
use core::marker::PhantomData;
use core::ptr;

use crate::map::{free_nodes_only, Pos};
use crate::node::{Entry, Leaf, Node};

/// A double-ended cursor pair over the leaf chain.
///
/// `front`/`front_idx` address the next entry to yield from the front;
/// `back`/`back_idx` address the position one past the next entry to yield
/// from the back. `remaining` alone decides when iteration stops, so the two
/// cursors never need to be compared.
pub(crate) struct RawRange<V> {
    pub(crate) front: *mut Leaf<V>,
    pub(crate) front_idx: usize,
    pub(crate) back: *mut Leaf<V>,
    pub(crate) back_idx: usize,
    pub(crate) remaining: usize,
}

impl<V> Clone for RawRange<V> {
    fn clone(&self) -> Self {
        RawRange { ..*self }
    }
}

impl<V> RawRange<V> {
    /// The entries from `front` up to, but not including, `back`; none if
    /// `back` does not come after `front`. Both are positions in one tree.
    pub(crate) fn between(front: Pos<V>, back: Pos<V>) -> Self {
        RawRange {
            front: front.leaf,
            front_idx: front.idx,
            back: back.leaf,
            back_idx: back.idx,
            remaining: back.rank.saturating_sub(front.rank),
        }
    }

    /// # Safety
    /// The tree the range was created from must be alive and structurally
    /// unmodified since then.
    #[inline]
    unsafe fn next(&mut self) -> *mut Entry<V> {
        if self.remaining == 0 {
            return ptr::null_mut();
        }
        // SAFETY: `remaining > 0` means there is an entry at or after the
        // front cursor; leaves are never empty, so one hop suffices.
        unsafe {
            if self.front_idx >= (*self.front).base.len as usize {
                self.front = (*self.front).next;
                self.front_idx = 0;
            }
            let e = *(*self.front).base.keys.get_unchecked(self.front_idx);
            self.front_idx += 1;
            self.remaining -= 1;
            e
        }
    }

    /// # Safety
    /// Same as [`RawRange::next`].
    #[inline]
    unsafe fn next_back(&mut self) -> *mut Entry<V> {
        if self.remaining == 0 {
            return ptr::null_mut();
        }
        // SAFETY: `remaining > 0` means there is an entry before the back
        // cursor; leaves are never empty, so one hop suffices.
        unsafe {
            if self.back_idx == 0 {
                self.back = (*self.back).prev;
                self.back_idx = (*self.back).base.len as usize;
            }
            self.back_idx -= 1;
            self.remaining -= 1;
            *(*self.back).base.keys.get_unchecked(self.back_idx)
        }
    }

    /// Leaves out the next `n` entries from the front, or all of them if there
    /// are not that many. Goes from leaf to leaf and does not look at entries.
    ///
    /// # Safety
    /// Same as [`RawRange::next`].
    #[inline]
    unsafe fn skip(&mut self, n: usize) {
        if n >= self.remaining {
            self.remaining = 0;
            return;
        }
        self.remaining -= n;
        self.front_idx += n;
        // SAFETY: there is still an entry at or after the front cursor, so the
        // chain does not end before the leaf that holds it.
        unsafe {
            while self.front_idx >= (*self.front).base.len as usize {
                self.front_idx -= (*self.front).base.len as usize;
                self.front = (*self.front).next;
            }
        }
    }
}

/// Iterator over `(&[u8], &V)` in ascending key order.
pub struct Iter<'a, V> {
    raw: RawRange<V>,
    _marker: PhantomData<&'a V>,
}

// SAFETY: `Iter` is semantically a collection of `&'a V` and `&'a [u8]`.
unsafe impl<V: Sync> Send for Iter<'_, V> {}
// SAFETY: as above.
unsafe impl<V: Sync> Sync for Iter<'_, V> {}

impl<V> Iter<'_, V> {
    pub(crate) fn new(raw: RawRange<V>) -> Self {
        Iter {
            raw,
            _marker: PhantomData,
        }
    }
}

impl<V> Clone for Iter<'_, V> {
    fn clone(&self) -> Self {
        Iter {
            raw: self.raw.clone(),
            _marker: PhantomData,
        }
    }
}

impl<'a, V> Iterator for Iter<'a, V> {
    type Item = (&'a [u8], &'a V);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        // SAFETY: the map is borrowed for `'a`, so it is alive and unmodified.
        unsafe {
            let e = self.raw.next();
            if e.is_null() {
                None
            } else {
                Some((Entry::key(e), &(*e).value))
            }
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.raw.remaining, Some(self.raw.remaining))
    }

    fn count(self) -> usize {
        self.raw.remaining
    }

    fn last(mut self) -> Option<Self::Item> {
        self.next_back()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        // SAFETY: as in `next`.
        unsafe { self.raw.skip(n) };
        self.next()
    }
}

impl<V> DoubleEndedIterator for Iter<'_, V> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        // SAFETY: as in `next`.
        unsafe {
            let e = self.raw.next_back();
            if e.is_null() {
                None
            } else {
                Some((Entry::key(e), &(*e).value))
            }
        }
    }
}

impl<V> ExactSizeIterator for Iter<'_, V> {}
impl<V> FusedIterator for Iter<'_, V> {}

/// Iterator over `(&[u8], &mut V)` in ascending key order.
pub struct IterMut<'a, V> {
    raw: RawRange<V>,
    _marker: PhantomData<&'a mut V>,
}

// SAFETY: `IterMut` is semantically a collection of `&'a mut V`.
unsafe impl<V: Send> Send for IterMut<'_, V> {}
// SAFETY: sharing an `IterMut` gives no access to `V` at all.
unsafe impl<V: Sync> Sync for IterMut<'_, V> {}

impl<V> IterMut<'_, V> {
    pub(crate) fn new(raw: RawRange<V>) -> Self {
        IterMut {
            raw,
            _marker: PhantomData,
        }
    }
}

impl<'a, V> Iterator for IterMut<'a, V> {
    type Item = (&'a [u8], &'a mut V);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        // SAFETY: the map is mutably borrowed for `'a`; every entry is
        // yielded at most once, so the `&mut V` do not alias.
        unsafe {
            let e = self.raw.next();
            if e.is_null() {
                None
            } else {
                Some((Entry::key(e), &mut (*e).value))
            }
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.raw.remaining, Some(self.raw.remaining))
    }

    fn count(self) -> usize {
        self.raw.remaining
    }

    fn last(mut self) -> Option<Self::Item> {
        self.next_back()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        // SAFETY: as in `next`.
        unsafe { self.raw.skip(n) };
        self.next()
    }
}

impl<V> DoubleEndedIterator for IterMut<'_, V> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        // SAFETY: as in `next`.
        unsafe {
            let e = self.raw.next_back();
            if e.is_null() {
                None
            } else {
                Some((Entry::key(e), &mut (*e).value))
            }
        }
    }
}

impl<V> ExactSizeIterator for IterMut<'_, V> {}
impl<V> FusedIterator for IterMut<'_, V> {}

/// Iterator over the keys in ascending order.
pub struct Keys<'a, V>(pub(crate) Iter<'a, V>);

impl<V> Clone for Keys<'_, V> {
    fn clone(&self) -> Self {
        Keys(self.0.clone())
    }
}

impl<'a, V> Iterator for Keys<'a, V> {
    type Item = &'a [u8];
    #[inline]
    fn next(&mut self) -> Option<&'a [u8]> {
        self.0.next().map(|(k, _)| k)
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
    fn count(self) -> usize {
        self.0.count()
    }
    fn last(mut self) -> Option<Self::Item> {
        self.next_back()
    }
    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        self.0.nth(n).map(|(k, _)| k)
    }
}

impl<V> DoubleEndedIterator for Keys<'_, V> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.0.next_back().map(|(k, _)| k)
    }
}

impl<V> ExactSizeIterator for Keys<'_, V> {}
impl<V> FusedIterator for Keys<'_, V> {}

/// Iterator over the values in ascending key order.
pub struct Values<'a, V>(pub(crate) Iter<'a, V>);

impl<V> Clone for Values<'_, V> {
    fn clone(&self) -> Self {
        Values(self.0.clone())
    }
}

impl<'a, V> Iterator for Values<'a, V> {
    type Item = &'a V;
    #[inline]
    fn next(&mut self) -> Option<&'a V> {
        self.0.next().map(|(_, v)| v)
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
    fn count(self) -> usize {
        self.0.count()
    }
    fn last(mut self) -> Option<Self::Item> {
        self.next_back()
    }
    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        self.0.nth(n).map(|(_, v)| v)
    }
}

impl<V> DoubleEndedIterator for Values<'_, V> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.0.next_back().map(|(_, v)| v)
    }
}

impl<V> ExactSizeIterator for Values<'_, V> {}
impl<V> FusedIterator for Values<'_, V> {}

/// Iterator over mutable values in ascending key order.
pub struct ValuesMut<'a, V>(pub(crate) IterMut<'a, V>);

impl<'a, V> Iterator for ValuesMut<'a, V> {
    type Item = &'a mut V;
    #[inline]
    fn next(&mut self) -> Option<&'a mut V> {
        self.0.next().map(|(_, v)| v)
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
    fn count(self) -> usize {
        self.0.count()
    }
    fn last(mut self) -> Option<Self::Item> {
        self.next_back()
    }
    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        self.0.nth(n).map(|(_, v)| v)
    }
}

impl<V> DoubleEndedIterator for ValuesMut<'_, V> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.0.next_back().map(|(_, v)| v)
    }
}

impl<V> ExactSizeIterator for ValuesMut<'_, V> {}
impl<V> FusedIterator for ValuesMut<'_, V> {}

/// Owning iterator over `(Box<[u8]>, V)` in ascending key order.
pub struct IntoIter<V> {
    root: *mut Node<V>,
    raw: RawRange<V>,
    _marker: PhantomData<Box<(Box<[u8]>, V)>>,
}

// SAFETY: `IntoIter` owns its entries like the map did.
unsafe impl<V: Send> Send for IntoIter<V> {}
// SAFETY: sharing an `IntoIter` gives no access to `V`.
unsafe impl<V: Sync> Sync for IntoIter<V> {}

impl<V> IntoIter<V> {
    pub(crate) fn new(root: *mut Node<V>, raw: RawRange<V>) -> Self {
        IntoIter {
            root,
            raw,
            _marker: PhantomData,
        }
    }

    /// Drops the entries not yet yielded. The cursor moves past an entry, and
    /// its memory is released, before its value is dropped; if that panics,
    /// calling this again continues with the next entry.
    fn free_entries(&mut self) {
        // SAFETY: as in `next`.
        unsafe {
            loop {
                let e = self.raw.next();
                if e.is_null() {
                    break;
                }
                drop(Entry::free(e));
            }
        }
    }
}

impl<V> Iterator for IntoIter<V> {
    type Item = (Box<[u8]>, V);

    fn next(&mut self) -> Option<Self::Item> {
        // SAFETY: the nodes stay allocated until `drop`; each entry is
        // yielded (and freed) exactly once.
        unsafe {
            let e = self.raw.next();
            if e.is_null() {
                None
            } else {
                Some(Entry::into_parts(e))
            }
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.raw.remaining, Some(self.raw.remaining))
    }
}

impl<V> DoubleEndedIterator for IntoIter<V> {
    fn next_back(&mut self) -> Option<Self::Item> {
        // SAFETY: as in `next`.
        unsafe {
            let e = self.raw.next_back();
            if e.is_null() {
                None
            } else {
                Some(Entry::into_parts(e))
            }
        }
    }
}

impl<V> ExactSizeIterator for IntoIter<V> {}
impl<V> FusedIterator for IntoIter<V> {}

impl<V> Drop for IntoIter<V> {
    fn drop(&mut self) {
        /// Frees whatever the iterator still owns: entries first, then nodes.
        struct Rest<'a, V>(&'a mut IntoIter<V>);

        impl<V> Drop for Rest<'_, V> {
            fn drop(&mut self) {
                self.0.free_entries();
                if !self.0.root.is_null() {
                    // SAFETY: the iterator owns the nodes and is done with them.
                    unsafe { free_nodes_only(self.0.root) };
                }
            }
        }

        // The destructor of a value may panic. Unwinding then drops `rest`,
        // which carries on with the next entry, so nothing leaks. (A second
        // panic while unwinding aborts, as everywhere.)
        let rest = Rest(self);
        rest.0.free_entries();
    }
}
