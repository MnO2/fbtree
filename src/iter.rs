//! Iterators over [`FbTreeMap`](crate::FbTreeMap).

use alloc::boxed::Box;
use core::fmt;
use core::iter::FusedIterator;
use core::marker::PhantomData;
use core::ptr::NonNull;

use crate::map::{free_nodes_only, KeyFmt, Pos};
use crate::node::{Entry, Leaf, Node};

/// A double-ended cursor pair over the leaf chain.
///
/// `front`/`front_idx` address the next entry to yield from the front;
/// `back`/`back_idx` address the position one past the next entry to yield
/// from the back. `remaining` alone decides when iteration stops, so the two
/// cursors never need to be compared.
pub(crate) struct RawRange<V> {
    front: *const Leaf<V>,
    front_idx: usize,
    back: *const Leaf<V>,
    back_idx: usize,
    remaining: usize,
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
    unsafe fn next(&mut self) -> Option<NonNull<Entry<V>>> {
        if self.remaining == 0 {
            return None;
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
            NonNull::new(e.cast_mut())
        }
    }

    /// # Safety
    /// Same as [`RawRange::next`].
    #[inline]
    unsafe fn next_back(&mut self) -> Option<NonNull<Entry<V>>> {
        if self.remaining == 0 {
            return None;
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
            let e = *(*self.back).base.keys.get_unchecked(self.back_idx);
            NonNull::new(e.cast_mut())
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

    /// Like [`RawRange::skip`], from the back.
    ///
    /// # Safety
    /// Same as [`RawRange::next`].
    #[inline]
    unsafe fn skip_back(&mut self, mut n: usize) {
        if n >= self.remaining {
            self.remaining = 0;
            return;
        }
        self.remaining -= n;
        // SAFETY: there is still an entry before the back cursor, so the chain
        // does not end before the leaf that holds it.
        unsafe {
            while n > self.back_idx {
                n -= self.back_idx;
                self.back = (*self.back).prev;
                self.back_idx = (*self.back).base.len as usize;
            }
        }
        self.back_idx -= n;
    }
}

/// `min` and `max` of an iterator whose items are in ascending order. (Entries
/// are ordered by their keys, and no two keys are equal.)
macro_rules! min_and_max_at_the_ends {
    () => {
        fn min(mut self) -> Option<Self::Item>
        where
            Self::Item: Ord,
        {
            self.next()
        }

        fn max(mut self) -> Option<Self::Item>
        where
            Self::Item: Ord,
        {
            self.next_back()
        }
    };
}
pub(crate) use min_and_max_at_the_ends;

/// Implements the iterator traits for a type that wraps one of the iterators over
/// entries, or another such type, as its only field. `$convert` turns an item of
/// that one into an `$item`; `$methods` are further methods of `Iterator`.
///
/// Every method that can skip entries is passed on, because the default would go
/// through them one by one.
macro_rules! wrap_iterator {
    ([$($generics:tt)*] $wrapper:ty, $item:ty, $convert:expr, { $($methods:tt)* }) => {
        impl<$($generics)*> Iterator for $wrapper {
            type Item = $item;

            #[inline]
            fn next(&mut self) -> Option<Self::Item> {
                self.0.next().map($convert)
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
                self.0.nth(n).map($convert)
            }

            $($methods)*
        }

        impl<$($generics)*> DoubleEndedIterator for $wrapper {
            #[inline]
            fn next_back(&mut self) -> Option<Self::Item> {
                self.0.next_back().map($convert)
            }

            #[inline]
            fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
                self.0.nth_back(n).map($convert)
            }
        }

        impl<$($generics)*> ExactSizeIterator for $wrapper {}
        impl<$($generics)*> core::iter::FusedIterator for $wrapper {}
    };
}
pub(crate) use wrap_iterator;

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

impl<V: fmt::Debug> fmt::Debug for Iter<'_, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list()
            .entries(self.clone().map(|(k, v)| (KeyFmt(k), v)))
            .finish()
    }
}

impl<'a, V> Iterator for Iter<'a, V> {
    type Item = (&'a [u8], &'a V);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        // SAFETY: the map is borrowed for `'a`, so it is alive and unmodified.
        unsafe { self.raw.next().map(|e| Entry::pair(e.as_ptr())) }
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

    min_and_max_at_the_ends!();
}

impl<V> DoubleEndedIterator for Iter<'_, V> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        // SAFETY: as in `next`.
        unsafe { self.raw.next_back().map(|e| Entry::pair(e.as_ptr())) }
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        // SAFETY: as in `next`.
        unsafe { self.raw.skip_back(n) };
        self.next_back()
    }
}

impl<V> ExactSizeIterator for Iter<'_, V> {}
impl<V> FusedIterator for Iter<'_, V> {}

/// Iterator over `(&[u8], &mut V)` in ascending key order.
pub struct IterMut<'a, V> {
    raw: RawRange<V>,
    /// Makes the type invariant in `V`, as `&'a mut V` is. `RawRange` does not, and
    /// without it safe code could write a short-lived reference into a map of
    /// long-lived ones:
    ///
    /// ```compile_fail
    /// use feature_btree::iter::IterMut;
    /// fn shorten<'a>(it: IterMut<'a, &'static str>) -> IterMut<'a, &'a str> {
    ///     it
    /// }
    /// ```
    _marker: PhantomData<&'a mut V>,
}

// SAFETY: `IterMut` is semantically a collection of `&'a mut V`.
unsafe impl<V: Send> Send for IterMut<'_, V> {}
// SAFETY: sharing an `IterMut` only gives access to `&V`, see `rest`.
unsafe impl<V: Sync> Sync for IterMut<'_, V> {}

impl<V> IterMut<'_, V> {
    pub(crate) fn new(raw: RawRange<V>) -> Self {
        IterMut {
            raw,
            _marker: PhantomData,
        }
    }

    /// The entries not yet yielded, for looking at them. No `&mut V` to any of
    /// them exists, and none can be handed out while `self` is borrowed.
    fn rest(&self) -> Iter<'_, V> {
        Iter::new(self.raw.clone())
    }
}

impl<V: fmt::Debug> fmt::Debug for IterMut<'_, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.rest().fmt(f)
    }
}

impl<'a, V> Iterator for IterMut<'a, V> {
    type Item = (&'a [u8], &'a mut V);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        // SAFETY: the map is mutably borrowed for `'a`; every entry is
        // yielded at most once, so the `&mut V` do not alias.
        unsafe { self.raw.next().map(|e| Entry::pair_mut(e.as_ptr())) }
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

    min_and_max_at_the_ends!();
}

impl<V> DoubleEndedIterator for IterMut<'_, V> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        // SAFETY: as in `next`.
        unsafe { self.raw.next_back().map(|e| Entry::pair_mut(e.as_ptr())) }
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        // SAFETY: as in `next`.
        unsafe { self.raw.skip_back(n) };
        self.next_back()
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

impl<V> fmt::Debug for Keys<'_, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.clone().map(KeyFmt)).finish()
    }
}

wrap_iterator!(['a, V] Keys<'a, V>, &'a [u8], |(k, _)| k, { min_and_max_at_the_ends!(); });

/// Iterator over the values in ascending key order.
pub struct Values<'a, V>(pub(crate) Iter<'a, V>);

impl<V> Clone for Values<'_, V> {
    fn clone(&self) -> Self {
        Values(self.0.clone())
    }
}

impl<V: fmt::Debug> fmt::Debug for Values<'_, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.clone()).finish()
    }
}

wrap_iterator!(['a, V] Values<'a, V>, &'a V, |(_, v)| v, {});

/// Iterator over mutable values in ascending key order.
pub struct ValuesMut<'a, V>(pub(crate) IterMut<'a, V>);

impl<V: fmt::Debug> fmt::Debug for ValuesMut<'_, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Values(self.0.rest()).fmt(f)
    }
}

wrap_iterator!(['a, V] ValuesMut<'a, V>, &'a mut V, |(_, v)| v, {});

/// Owning iterator over `(Box<[u8]>, V)` in ascending key order.
pub struct IntoIter<V> {
    root: *const Node<V>,
    raw: RawRange<V>,
    _marker: PhantomData<Box<(Box<[u8]>, V)>>,
}

// SAFETY: `IntoIter` owns its entries like the map did.
unsafe impl<V: Send> Send for IntoIter<V> {}
// SAFETY: sharing an `IntoIter` only gives access to `&V`, see `rest`.
unsafe impl<V: Sync> Sync for IntoIter<V> {}

impl<V> IntoIter<V> {
    pub(crate) fn new(root: *const Node<V>, raw: RawRange<V>) -> Self {
        IntoIter {
            root,
            raw,
            _marker: PhantomData,
        }
    }

    /// The entries not yet yielded, for looking at them.
    pub(crate) fn rest(&self) -> Iter<'_, V> {
        Iter::new(self.raw.clone())
    }

    /// Drops the next `n` entries, or all that are left if there are not that
    /// many, without copying their keys. The cursor moves past an entry, and its
    /// memory is released, before its value is dropped; if that panics, calling
    /// this again continues with the next entry.
    fn free_front(&mut self, n: usize) {
        // SAFETY: as in `next`.
        unsafe {
            for _ in 0..n {
                let Some(e) = self.raw.next() else { break };
                drop(Entry::free(e.as_ptr()));
            }
        }
    }

    /// Like [`IntoIter::free_front`], from the back.
    fn free_back(&mut self, n: usize) {
        // SAFETY: as in `next`.
        unsafe {
            for _ in 0..n {
                let Some(e) = self.raw.next_back() else { break };
                drop(Entry::free(e.as_ptr()));
            }
        }
    }
}

impl<V: fmt::Debug> fmt::Debug for IntoIter<V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.rest().fmt(f)
    }
}

impl<V> Iterator for IntoIter<V> {
    type Item = (Box<[u8]>, V);

    fn next(&mut self) -> Option<Self::Item> {
        // SAFETY: the nodes stay allocated until `drop`; each entry is
        // yielded (and freed) exactly once.
        unsafe { self.raw.next().map(|e| Entry::into_parts(e.as_ptr())) }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.raw.remaining, Some(self.raw.remaining))
    }

    // `count`, `last`, `min` and `max` leave entries out; dropping `self` frees
    // them.

    fn count(self) -> usize {
        self.raw.remaining
    }

    fn last(mut self) -> Option<Self::Item> {
        self.next_back()
    }

    min_and_max_at_the_ends!();

    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        self.free_front(n);
        self.next()
    }
}

impl<V> DoubleEndedIterator for IntoIter<V> {
    fn next_back(&mut self) -> Option<Self::Item> {
        // SAFETY: as in `next`.
        unsafe { self.raw.next_back().map(|e| Entry::into_parts(e.as_ptr())) }
    }

    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        self.free_back(n);
        self.next_back()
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
                self.0.free_front(usize::MAX);
                if !self.0.root.is_null() {
                    // SAFETY: the iterator owns the nodes and is done with them.
                    unsafe { free_nodes_only(self.0.root.cast_mut()) };
                }
            }
        }

        // The destructor of a value may panic. Unwinding then drops `rest`,
        // which carries on with the next entry, so nothing leaks. (A second
        // panic while unwinding aborts, as everywhere.)
        let rest = Rest(self);
        rest.0.free_front(usize::MAX);
    }
}
