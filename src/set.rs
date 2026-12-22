//! [`FbTreeSet`]: an ordered set of byte strings.

use alloc::boxed::Box;
use core::fmt;
use core::iter::FusedIterator;
use core::ops::RangeBounds;

use crate::iter;
use crate::map::FbTreeMap;

/// An ordered set of byte strings with `O(log n)` rank queries, implemented
/// as a Feature B+ tree. See [`FbTreeMap`] for details.
///
/// ```
/// use feature_btree::FbTreeSet;
///
/// let mut s = FbTreeSet::new();
/// assert!(s.insert(b"pear"));
/// assert!(s.insert(b"apple"));
/// assert!(!s.insert(b"pear"));
/// assert_eq!(s.rank(b"pear"), Ok(1));
/// assert_eq!(s.first(), Some(&b"apple"[..]));
/// ```
#[derive(Clone, Default, PartialEq, Eq)]
pub struct FbTreeSet {
    map: FbTreeMap<()>,
}

impl FbTreeSet {
    /// Creates an empty set. Does not allocate.
    pub const fn new() -> Self {
        FbTreeSet {
            map: FbTreeMap::new(),
        }
    }

    /// Number of keys.
    pub fn len(&self) -> usize {
        self.map.len()
    }

    /// `true` if the set is empty.
    pub fn is_empty(&self) -> bool {
        self.map.is_empty()
    }

    /// Removes all keys.
    pub fn clear(&mut self) {
        self.map.clear()
    }

    /// Adds `key`. Returns `true` if it was not present before.
    pub fn insert(&mut self, key: &[u8]) -> bool {
        self.map.insert(key, ()).is_none()
    }

    /// Removes `key`. Returns `true` if it was present.
    pub fn remove(&mut self, key: &[u8]) -> bool {
        self.map.remove(key).is_some()
    }

    /// `true` if the set contains `key`.
    pub fn contains(&self, key: &[u8]) -> bool {
        self.map.contains_key(key)
    }

    /// The smallest key.
    pub fn first(&self) -> Option<&[u8]> {
        self.map.first_key_value().map(|(k, _)| k)
    }

    /// The greatest key.
    pub fn last(&self) -> Option<&[u8]> {
        self.map.last_key_value().map(|(k, _)| k)
    }

    /// Removes and returns the smallest key.
    pub fn pop_first(&mut self) -> Option<Box<[u8]>> {
        self.map.pop_first().map(|(k, _)| k)
    }

    /// Removes and returns the greatest key.
    pub fn pop_last(&mut self) -> Option<Box<[u8]>> {
        self.map.pop_last().map(|(k, _)| k)
    }

    /// Number of keys strictly smaller than `key`: `Ok` if `key` is present,
    /// `Err` otherwise.
    pub fn rank(&self, key: &[u8]) -> Result<usize, usize> {
        self.map.rank(key)
    }

    /// The key with the given rank (0 is the smallest).
    pub fn get_by_rank(&self, rank: usize) -> Option<&[u8]> {
        self.map.get_by_rank(rank).map(|(k, _)| k)
    }

    /// Iterates over the keys in ascending order.
    pub fn iter(&self) -> Iter<'_> {
        Iter(self.map.keys())
    }

    /// Iterates over the keys in `range`, in ascending order.
    pub fn range<K, R>(&self, range: R) -> Iter<'_>
    where
        K: AsRef<[u8]> + ?Sized,
        R: RangeBounds<K>,
    {
        Iter(iter::Keys(self.map.range(range)))
    }

    /// Iterates over the keys whose ranks fall in `range`.
    pub fn range_by_rank<R: RangeBounds<usize>>(&self, range: R) -> Iter<'_> {
        Iter(iter::Keys(self.map.range_by_rank(range)))
    }

    /// The underlying map.
    #[doc(hidden)]
    pub fn as_map(&self) -> &FbTreeMap<()> {
        &self.map
    }
}

/// Iterator over the keys of an [`FbTreeSet`] in ascending order.
#[derive(Clone)]
pub struct Iter<'a>(iter::Keys<'a, ()>);

impl<'a> Iterator for Iter<'a> {
    type Item = &'a [u8];
    #[inline]
    fn next(&mut self) -> Option<&'a [u8]> {
        self.0.next()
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
        self.0.nth(n)
    }
}

impl DoubleEndedIterator for Iter<'_> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.0.next_back()
    }
}

impl ExactSizeIterator for Iter<'_> {}
impl FusedIterator for Iter<'_> {}

/// Owning iterator over the keys of an [`FbTreeSet`].
pub struct IntoIter(iter::IntoIter<()>);

impl Iterator for IntoIter {
    type Item = Box<[u8]>;
    fn next(&mut self) -> Option<Box<[u8]>> {
        self.0.next().map(|(k, _)| k)
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
}

impl DoubleEndedIterator for IntoIter {
    fn next_back(&mut self) -> Option<Self::Item> {
        self.0.next_back().map(|(k, _)| k)
    }
}

impl ExactSizeIterator for IntoIter {}
impl FusedIterator for IntoIter {}

impl IntoIterator for FbTreeSet {
    type Item = Box<[u8]>;
    type IntoIter = IntoIter;
    fn into_iter(self) -> IntoIter {
        IntoIter(self.map.into_iter())
    }
}

impl<'a> IntoIterator for &'a FbTreeSet {
    type Item = &'a [u8];
    type IntoIter = Iter<'a>;
    fn into_iter(self) -> Iter<'a> {
        self.iter()
    }
}

impl<K: AsRef<[u8]>> Extend<K> for FbTreeSet {
    fn extend<I: IntoIterator<Item = K>>(&mut self, iter: I) {
        for k in iter {
            self.insert(k.as_ref());
        }
    }
}

impl<K: AsRef<[u8]>> FromIterator<K> for FbTreeSet {
    fn from_iter<I: IntoIterator<Item = K>>(iter: I) -> Self {
        let mut s = Self::new();
        s.extend(iter);
        s
    }
}

impl fmt::Debug for FbTreeSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_set()
            .entries(self.iter().map(crate::map::KeyFmt))
            .finish()
    }
}
