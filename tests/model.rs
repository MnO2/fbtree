//! Differential tests against `std::collections::BTreeMap`, with the full
//! structural invariant check after every mutation.

mod common;
use common::*;
use feature_btree::{FbTreeMap, FbTreeSet, NODE_CAPACITY};
use std::collections::BTreeMap;
use std::ops::Bound;

/// Full comparison of the two maps: invariants, length, forward and backward
/// iteration, first and last entry.
fn check_same(m: &FbTreeMap<u64>, model: &BTreeMap<Vec<u8>, u64>) {
    m.check_invariants();
    assert_eq!(m.len(), model.len());
    assert_eq!(m.is_empty(), model.is_empty());
    assert!(m
        .iter()
        .map(|(k, v)| (k, *v))
        .eq(model.iter().map(|(k, v)| (&k[..], *v))));
    assert!(m
        .iter()
        .rev()
        .map(|(k, v)| (k, *v))
        .eq(model.iter().rev().map(|(k, v)| (&k[..], *v))));
    assert_eq!(
        m.first_key_value().map(|(k, v)| (k.to_vec(), *v)),
        model.iter().next().map(|(k, v)| (k.clone(), *v))
    );
    assert_eq!(
        m.last_key_value().map(|(k, v)| (k.to_vec(), *v)),
        model.iter().next_back().map(|(k, v)| (k.clone(), *v))
    );
}

/// Applies `ops` random operations to both maps and compares every result.
/// Every `full_check_every` steps the maps are compared in full and random
/// key ranges and rank ranges are checked as well.
fn run(seed: u64, d: Dist, ops: usize, full_check_every: usize) {
    let mut rng = Rng(seed);
    let mut m: FbTreeMap<u64> = FbTreeMap::new();
    let mut model: BTreeMap<Vec<u8>, u64> = BTreeMap::new();
    // Phases bias the op mix so the tree grows, churns, then drains.
    for step in 0..ops {
        let phase = step * 4 / ops;
        let ins_weight = match phase {
            0 => 70,
            1 => 45,
            2 => 45,
            _ => 15,
        };
        let r = rng.below(100);
        let k = gen_key(&mut rng, d);
        if r < ins_weight {
            let v = rng.next();
            assert_eq!(m.insert(&k, v), model.insert(k.clone(), v), "insert {k:?}");
        } else if r < 88 {
            assert_eq!(m.remove(&k), model.remove(&k), "remove {k:?}");
        } else if r < 91 {
            let got = m.pop_first().map(|(k, v)| (k.into_vec(), v));
            assert_eq!(got, model.pop_first());
        } else if r < 94 {
            let got = m.pop_last().map(|(k, v)| (k.into_vec(), v));
            assert_eq!(got, model.pop_last());
        } else if r < 96 {
            // remove an existing key chosen by rank
            if !model.is_empty() {
                let i = rng.below(model.len() as u64) as usize;
                let key = m.get_by_rank(i).unwrap().0.to_vec();
                assert_eq!(model.keys().nth(i), Some(&key));
                assert_eq!(
                    m.remove_entry(&key).map(|(k, v)| (k.into_vec(), v)),
                    model.remove_entry(&key)
                );
            }
        } else {
            if let Some(v) = m.get_mut(&k) {
                *v = v.wrapping_add(1);
                *model.get_mut(&k).unwrap() = *v;
            } else {
                assert!(!model.contains_key(&k));
            }
        }
        // Under Miri the O(n) structural check is too slow to run every step.
        if !cfg!(miri) || step % 8 == 0 {
            m.check_invariants();
        }
        assert_eq!(m.len(), model.len());

        // Point queries with a fresh key (hit or miss).
        let probe = gen_key(&mut rng, d);
        assert_eq!(m.get(&probe), model.get(&probe), "get {probe:?}");
        assert_eq!(m.contains_key(&probe), model.contains_key(&probe));
        let lt = model
            .range::<[u8], _>((Bound::Unbounded, Bound::Excluded(&probe[..])))
            .count();
        let want = if model.contains_key(&probe) {
            Ok(lt)
        } else {
            Err(lt)
        };
        assert_eq!(m.rank(&probe), want, "rank {probe:?}");
        if !model.is_empty() {
            let i = rng.below(model.len() as u64 + 1) as usize;
            assert_eq!(
                m.get_by_rank(i).map(|(k, v)| (k, *v)),
                model.iter().nth(i).map(|(k, v)| (&k[..], *v))
            );
        }

        if step % full_check_every == 0 {
            check_same(&m, &model);
            // Random key range, all four bound combinations.
            let (a, b) = (gen_key(&mut rng, d), gen_key(&mut rng, d));
            let (lo, hi) = if a <= b { (a, b) } else { (b, a) };
            for (sb, eb) in [
                (Bound::Included(&lo[..]), Bound::Excluded(&hi[..])),
                (Bound::Included(&lo[..]), Bound::Included(&hi[..])),
                (Bound::Excluded(&lo[..]), Bound::Included(&hi[..])),
                (Bound::Unbounded, Bound::Excluded(&hi[..])),
                (Bound::Excluded(&lo[..]), Bound::Unbounded),
            ] {
                if lo == hi && matches!((sb, eb), (Bound::Excluded(_), Bound::Excluded(_))) {
                    continue; // BTreeMap panics on this one
                }
                let want: Vec<_> = model
                    .range::<[u8], _>((sb, eb))
                    .map(|(k, v)| (k.clone(), *v))
                    .collect();
                let got: Vec<_> = m
                    .range::<[u8], _>((sb, eb))
                    .map(|(k, v)| (k.to_vec(), *v))
                    .collect();
                assert_eq!(got, want);
                let got_rev: Vec<_> = m
                    .range::<[u8], _>((sb, eb))
                    .rev()
                    .map(|(k, v)| (k.to_vec(), *v))
                    .collect();
                assert!(got_rev.iter().eq(want.iter().rev()));
            }
            // Random rank range, consumed from both ends alternately.
            let n = model.len();
            let s = rng.below(n as u64 + 2) as usize;
            let e = rng.below(n as u64 + 2) as usize;
            let want: Vec<_> = model
                .iter()
                .skip(s)
                .take(e.saturating_sub(s))
                .map(|(k, _)| k.clone())
                .collect();
            let mut it = m.range_by_rank(s..e);
            assert_eq!(it.len(), want.len());
            let (mut front, mut back) = (Vec::new(), Vec::new());
            while let Some((k, _)) = it.next() {
                front.push(k.to_vec());
                match it.next_back() {
                    Some((k, _)) => back.push(k.to_vec()),
                    None => break,
                }
            }
            back.reverse();
            front.extend(back);
            assert_eq!(front, want);
        }
    }
    check_same(&m, &model);

    // Clone, then drain what is left through the owning iterator.
    let c = m.clone();
    c.check_invariants();
    assert!(c == m);
    let drained: Vec<_> = c.into_iter().map(|(k, v)| (k.into_vec(), v)).collect();
    assert!(drained.iter().map(|(k, v)| (k, v)).eq(model.iter()));
    // Partially consumed owning iterator must free the rest.
    let mut it = m.clone().into_iter();
    it.next();
    it.next_back();
    drop(it);
    // Remove everything that is left, one by one.
    for k in model.keys() {
        assert!(m.remove(k).is_some());
        m.check_invariants();
    }
    assert!(m.is_empty());
    assert_eq!(m.debug_shape(), "[]");
}

/// Number of leaves, read off the printed shape of the tree.
fn count_leaves<V>(m: &FbTreeMap<V>) -> usize {
    m.debug_shape().matches('[').count()
}

/// Operations per run, scaled down under Miri and at fanout 4.
fn ops() -> usize {
    if cfg!(miri) {
        160
    } else if cfg!(feature = "tiny-nodes") {
        6000
    } else {
        12000
    }
}

#[test]
fn differential_all_distributions() {
    for (i, d) in ALL_DISTS.iter().enumerate() {
        let seeds: u64 = if cfg!(miri) { 1 } else { 4 };
        for seed in 0..seeds {
            run(1000 * (i as u64 + 1) + seed, *d, ops(), 37);
        }
    }
}

#[test]
fn ascending_and_descending_bulk() {
    let n: u64 = if cfg!(miri) { 250 } else { 60_000 };
    let mut up = FbTreeSet::new();
    let mut down = FbTreeSet::new();
    for i in 0..n {
        assert!(up.insert(&i.to_be_bytes()));
        assert!(down.insert(&(n - 1 - i).to_be_bytes()));
        if i % 997 == 0 {
            up.as_map().check_invariants();
            down.as_map().check_invariants();
        }
    }
    up.as_map().check_invariants();
    down.as_map().check_invariants();
    assert!(up == down);
    assert!(up.iter().eq((0..n)
        .map(|i| i.to_be_bytes())
        .collect::<Vec<_>>()
        .iter()
        .map(|k| &k[..])));
    for i in (0..n).step_by(101) {
        assert_eq!(up.rank(&i.to_be_bytes()), Ok(i as usize));
        assert_eq!(up.get_by_rank(i as usize), Some(&i.to_be_bytes()[..]));
    }
    // Sequential inserts must leave the nodes well filled: completely in
    // ascending order, up to the slack of a front split in descending order.
    if !cfg!(miri) {
        let leaves = count_leaves(up.as_map());
        assert!(
            leaves <= n as usize / NODE_CAPACITY + 2,
            "ascending inserts left {leaves} leaves"
        );
        let leaves = count_leaves(down.as_map());
        assert!(
            leaves <= n as usize / (NODE_CAPACITY - NODE_CAPACITY / 8) + 2,
            "descending inserts left {leaves} leaves"
        );
    }
    // Drain alternately from both ends.
    let (mut lo, mut hi) = (0, n);
    while lo < hi {
        assert_eq!(up.pop_first().as_deref(), Some(&lo.to_be_bytes()[..]));
        lo += 1;
        if lo < hi {
            hi -= 1;
            assert_eq!(up.pop_last().as_deref(), Some(&hi.to_be_bytes()[..]));
        }
        if lo % 499 == 0 {
            up.as_map().check_invariants();
        }
    }
    assert!(up.is_empty());
}

/// Inserting a new minimum and popping it again must not split a node every
/// time. Ascending inserts and `clone` fill the first leaf completely, so the
/// first insert at the front has to split it, but that split must leave enough
/// room for the following ones. (Nodes of four keys are too small for that.)
#[test]
#[cfg(not(feature = "tiny-nodes"))]
#[cfg_attr(miri, ignore = "slow, and about speed rather than memory safety")]
fn churn_at_the_front_does_not_split_every_round() {
    // Enough keys for the parent of the first leaf to be full as well.
    let n = 2 * NODE_CAPACITY * NODE_CAPACITY;
    let built: FbTreeMap<usize> = (1..=n).map(|i| (i.to_be_bytes(), i)).collect();
    let cloned = built.clone();
    for (what, mut m) in [("built in ascending order", built), ("cloned", cloned)] {
        let rounds = 50;
        let mut splits = 0;
        for _ in 0..rounds {
            let before = count_leaves(&m);
            m.insert(&0usize.to_be_bytes(), 0);
            splits += usize::from(count_leaves(&m) > before);
            assert_eq!(m.pop_first().map(|(_, v)| v), Some(0));
        }
        m.check_invariants();
        assert!(splits <= 1, "map {what}: {splits} splits in {rounds} rounds");
    }
}

/// A destructor that panics must not keep the remaining values from being
/// dropped. (Miri additionally checks that no node or entry leaks.)
#[test]
fn panicking_destructor_does_not_leak_the_rest() {
    use std::cell::Cell;
    use std::panic::{catch_unwind, resume_unwind, AssertUnwindSafe};

    /// Counts its drops. Dropping the value numbered `bad` panics.
    struct Value<'a> {
        id: usize,
        bad: usize,
        drops: &'a Cell<usize>,
    }
    impl Drop for Value<'_> {
        fn drop(&mut self) {
            self.drops.set(self.drops.get() + 1);
            if self.id == self.bad {
                resume_unwind(Box::new("a panic that does not call the panic hook"));
            }
        }
    }

    let n = 3 * NODE_CAPACITY + 7;
    let panics = |f: &mut dyn FnMut()| catch_unwind(AssertUnwindSafe(f)).is_err();
    for bad in [0, 1, NODE_CAPACITY - 1, NODE_CAPACITY, n / 2, n - 2, n - 1] {
        let drops = Cell::new(0);
        let value = |id| Value {
            id,
            bad,
            drops: &drops,
        };
        let build = || {
            (0..n)
                .map(|i| (i.to_be_bytes(), value(i)))
                .collect::<FbTreeMap<_>>()
        };

        let mut m = Some(build());
        assert!(panics(&mut || drop(m.take())));
        assert_eq!(drops.take(), n, "dropping the map, value {bad} panics");

        let mut m = build();
        assert!(panics(&mut || m.clear()));
        assert_eq!(drops.take(), n, "clearing the map, value {bad} panics");
        // The map is empty and can be used again.
        m.check_invariants();
        assert!(m.is_empty());
        m.insert(b"key", value(n));
        assert_eq!(m.len(), 1);
        drop(m);
        drops.take();

        // The owning iterator, after an entry was taken from each end.
        let mut it = build().into_iter();
        for (_key, v) in [it.next(), it.next_back()].into_iter().flatten() {
            std::mem::forget(v); // it may be the bad one
        }
        let mut it = Some(it);
        assert_eq!(panics(&mut || drop(it.take())), bad != 0 && bad != n - 1);
        assert_eq!(drops.take(), n - 2, "dropping the iterator, value {bad} panics");
    }
}

/// `insert` refuses a key longer than `u32::MAX` bytes and leaves the map as
/// it was.
#[test]
#[cfg(target_pointer_width = "64")]
#[cfg_attr(miri, ignore = "Miri really allocates the 4 GiB")]
fn oversized_key_is_refused() {
    use std::panic::{catch_unwind, AssertUnwindSafe};

    // Zeroed pages are only reserved until somebody reads them.
    let key = vec![0u8; u32::MAX as usize + 1];
    let mut m = FbTreeMap::new();
    for len in 0..2 {
        assert!(catch_unwind(AssertUnwindSafe(|| m.insert(&key, 0))).is_err());
        m.check_invariants();
        assert_eq!(m.len(), len);
        m.insert(b"\x01", 1);
    }
}

#[test]
fn edge_cases() {
    let mut m = FbTreeMap::new();
    assert_eq!(m.get(b""), None);
    assert_eq!(m.remove(b"x"), None);
    assert_eq!(m.pop_first(), None);
    assert_eq!(m.pop_last(), None);
    assert_eq!(m.rank(b"x"), Err(0));
    assert_eq!(m.iter().next(), None);
    assert_eq!(m.range::<[u8], _>(..).count(), 0);
    assert_eq!(m.height(), 0);
    // The empty key is a valid key and sorts first.
    assert_eq!(m.insert(b"", 1), None);
    assert_eq!(m.insert(b"\0", 2), None);
    assert_eq!(m.insert(b"\0\0", 3), None);
    assert_eq!(m.insert(b"", 10), Some(1));
    m.check_invariants();
    assert_eq!(m.get(b""), Some(&10));
    assert_eq!(m.rank(b"\0"), Ok(1));
    assert_eq!(m.rank(b"\0\0\0"), Err(3));
    assert_eq!(m.keys().collect::<Vec<_>>(), [&b""[..], b"\0", b"\0\0"]);
    assert_eq!(format!("{m:?}"), r#"{"": 10, "\x00": 2, "\x00\x00": 3}"#);
    // Inverted and empty ranges.
    assert_eq!(m.range(&b"\0\0"[..]..&b""[..]).count(), 0);
    #[allow(clippy::reversed_empty_ranges)]
    let inverted = m.range_by_rank(2..1).count();
    assert_eq!(inverted, 0);
    assert_eq!(m.range_by_rank(1..100).count(), 2);
    m.clear();
    m.check_invariants();
    assert!(m.is_empty());
    // Values are dropped exactly once.
    use std::rc::Rc;
    let token = Rc::new(());
    let mut m = FbTreeMap::new();
    for i in 0..500u32 {
        m.insert(&i.to_le_bytes(), token.clone());
    }
    assert_eq!(Rc::strong_count(&token), 501);
    for i in 0..100u32 {
        drop(m.remove(&i.to_le_bytes()));
    }
    assert!(m.insert(&200u32.to_le_bytes(), token.clone()).is_some());
    assert_eq!(Rc::strong_count(&token), 401);
    let mut it = m.into_iter();
    it.next();
    drop(it);
    assert_eq!(Rc::strong_count(&token), 1);
    // Zero-sized and over-aligned values.
    #[repr(align(64))]
    #[derive(Clone, Copy, PartialEq, Debug)]
    struct Big(u8);
    let mut m = FbTreeMap::new();
    for i in 0..300u16 {
        m.insert(&i.to_be_bytes(), Big(i as u8));
    }
    m.check_invariants();
    assert_eq!(m.get(&7u16.to_be_bytes()), Some(&Big(7)));
    for (_, v) in m.iter_mut() {
        v.0 = v.0.wrapping_add(1);
    }
    assert_eq!(m.values().next(), Some(&Big(1)));
}
