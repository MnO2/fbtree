//! Differential tests against `std::collections::BTreeMap` and `BTreeSet`,
//! with the full structural invariant check after every mutation.

mod common;
use common::*;
use feature_btree::{FbTreeMap, FbTreeSet, NODE_CAPACITY};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::{Bound, RangeBounds};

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

/// Takes all items of `it`, each from a randomly chosen end, and returns them
/// in order. Requires an exact `len()` before every step and nothing after the
/// last item. The items stay alive together, so that Miri notices if a mutable
/// iterator hands out the same value twice.
fn drain_both_ends<I>(rng: &mut Rng, mut it: I) -> Vec<I::Item>
where
    I: DoubleEndedIterator + ExactSizeIterator,
{
    let n = it.len();
    let (mut front, mut back) = (Vec::new(), Vec::new());
    for taken in 0..n {
        assert_eq!(it.len(), n - taken);
        if rng.below(2) == 0 {
            front.push(it.next().expect("ended too early"));
        } else {
            back.push(it.next_back().expect("ended too early"));
        }
    }
    assert!(it.next().is_none() && it.next_back().is_none());
    assert_eq!(it.len(), 0);
    front.extend(back.into_iter().rev());
    front
}

/// Compares the methods that do not go through all items one by one with those
/// of a plain vector: one of `count`, `last`, `min`, `max`, `nth` and `nth_back` per
/// call, at random.
fn check_shortcuts<T: Ord + std::fmt::Debug>(
    rng: &mut Rng,
    mut got: impl DoubleEndedIterator<Item = T> + ExactSizeIterator,
    want: impl Iterator<Item = T>,
) {
    let mut want = want.collect::<Vec<_>>().into_iter();
    // The cursors need not be at the ends, nor in different leaves.
    for _ in 0..rng.below(3) {
        assert_eq!((got.next(), got.next_back()), (want.next(), want.next_back()));
    }
    match rng.below(8) {
        0 => assert_eq!(got.count(), want.len()),
        1 => assert_eq!(got.last(), want.next_back()),
        2 => assert_eq!(got.min(), want.min()),
        3 => assert_eq!(got.max(), want.max()),
        _ => loop {
            // From one step to several leaves, and now and then past the end.
            let limits = [2, 2 * NODE_CAPACITY, want.len() + 2];
            let limit = limits[rng.below(3) as usize];
            let n = rng.below(limit as u64) as usize;
            let back = rng.below(2) == 0;
            let (g, w) = if back {
                (got.nth_back(n), want.nth_back(n))
            } else {
                (got.nth(n), want.nth(n))
            };
            assert_eq!((&g, got.len()), (&w, want.len()), "{n} skipped, back: {back}");
            if g.is_none() {
                assert_eq!((got.next(), got.next_back()), (None, None));
                break;
            }
            match rng.below(3) {
                0 => assert_eq!(got.next_back(), want.next_back()),
                1 => assert_eq!(got.next(), want.next()),
                _ => {}
            }
        },
    }
}

/// Every combination of an unbounded, inclusive or exclusive start at `a` with
/// such an end at `b`.
fn bound_pairs<T: Copy>(a: T, b: T) -> impl Iterator<Item = (Bound<T>, Bound<T>)> {
    let kinds = |x| [Bound::Unbounded, Bound::Included(x), Bound::Excluded(x)];
    kinds(a)
        .into_iter()
        .flat_map(move |start| kinds(b).map(|end| (start, end)))
}

/// Compares all items of a mutable iterator with the model's and changes both
/// sides in the same way.
fn check_and_change<'a, K: PartialEq + std::fmt::Debug>(
    got: impl IntoIterator<Item = (K, &'a mut u64)>,
    want: impl IntoIterator<Item = (K, &'a mut u64)>,
) {
    let (mut got, mut want) = (got.into_iter(), want.into_iter());
    loop {
        let (g, w) = (got.next(), want.next());
        assert_eq!(g, w);
        let (Some((_, v)), Some((_, w))) = (g, w) else {
            break;
        };
        *v = v.wrapping_mul(3).wrapping_add(1);
        *w = w.wrapping_mul(3).wrapping_add(1);
    }
}

/// Checks every iterator of the map, from both ends and with every kind of
/// bounds. The range bounds are random and not sorted: an inverted range has to
/// come out empty.
fn check_iterators(rng: &mut Rng, d: Dist, m: &mut FbTreeMap<u64>, model: &mut BTreeMap<Vec<u8>, u64>) {
    let (a, b) = (gen_key(rng, d), gen_key(rng, d));
    for bounds in bound_pairs(&a[..], &b[..]) {
        let inside = |k: &[u8]| RangeBounds::<[u8]>::contains(&bounds, k);
        let want = model.iter().filter(|(k, _)| inside(k));
        let got = drain_both_ends(rng, m.range::<[u8], _>(bounds));
        assert!(
            got.into_iter().eq(want.map(|(k, v)| (&k[..], v))),
            "range {bounds:?}"
        );
        let want = model.iter_mut().filter(|(k, _)| inside(k));
        let got = drain_both_ends(rng, m.range_mut::<[u8], _>(bounds));
        check_and_change(got, want.map(|(k, v)| (&k[..], v)));
    }
    let n = model.len() as u64;
    let (a, b) = (rng.below(n + 2) as usize, rng.below(n + 2) as usize);
    for bounds in bound_pairs(a, b) {
        let want = model.iter().enumerate().filter(|(r, _)| bounds.contains(r));
        let got = drain_both_ends(rng, m.range_by_rank(bounds));
        assert!(
            got.into_iter().eq(want.map(|(_, (k, v))| (&k[..], v))),
            "range_by_rank {bounds:?}"
        );
    }
    let got = drain_both_ends(rng, m.iter_mut());
    check_and_change(got, model.iter_mut().map(|(k, v)| (&k[..], v)));
    let got = drain_both_ends(rng, m.values_mut());
    check_and_change(
        got.into_iter().map(|v| ((), v)),
        model.values_mut().map(|v| ((), v)),
    );
    assert!(drain_both_ends(rng, m.keys()).into_iter().eq(model.keys()));
    assert!(drain_both_ends(rng, m.values()).into_iter().eq(model.values()));

    let a = gen_key(rng, d);
    let from_a = model.iter().filter(|(k, _)| **k >= a);
    check_shortcuts(rng, m.range(&a[..]..), from_a.map(|(k, v)| (&k[..], v)));
    check_shortcuts(rng, m.iter_mut(), model.iter_mut().map(|(k, v)| (&k[..], v)));
    check_shortcuts(rng, m.keys(), model.keys().map(|k| &k[..]));
    check_shortcuts(rng, m.values(), model.values());
    check_shortcuts(rng, m.values_mut(), model.values_mut());
    let owned = model.iter().map(|(k, v)| (Box::from(&k[..]), *v));
    check_shortcuts(rng, m.clone().into_iter(), owned);
}

/// Applies `ops` random operations to both maps and compares every result.
/// Every `full_check_every` steps all iterators are checked and the maps are
/// compared in full.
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
        assert_eq!(
            m.get_key_value(&probe),
            model.get_key_value(&probe).map(|(k, v)| (&k[..], v))
        );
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
            check_iterators(&mut rng, d, &mut m, &mut model);
            check_same(&m, &model);
        }
    }
    check_same(&m, &model);

    // Clone, then drain what is left through the owning iterator.
    let c = m.clone();
    c.check_invariants();
    assert!(c == m);
    let drained = drain_both_ends(&mut rng, c.into_iter());
    assert!(drained
        .iter()
        .map(|(k, v)| (&k[..], v))
        .eq(model.iter().map(|(k, v)| (&k[..], v))));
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

/// Operations per run, scaled down under Miri and at fanout 4.
fn ops() -> usize {
    if cfg!(miri) {
        160
    } else if cfg!(fbtree_tiny_nodes) {
        6000
    } else {
        12000
    }
}

#[test]
fn differential_all_distributions() {
    let (seeds, full_check_every) = if cfg!(miri) { (1, 75) } else { (4, 37) };
    for (i, d) in ALL_DISTS.iter().enumerate() {
        for seed in 0..seeds {
            run(1000 * (i as u64 + 1) + seed, *d, ops(), full_check_every);
        }
    }
}

/// The set is a thin wrapper around the map, so a shorter run is enough, but
/// it goes through every method.
#[test]
fn set_matches_btreeset() {
    let ops = if cfg!(miri) { 40 } else { 3000 };
    for (i, d) in ALL_DISTS.into_iter().enumerate() {
        let mut rng = Rng(500 + i as u64);
        let mut s = FbTreeSet::new();
        let mut model: BTreeSet<Vec<u8>> = BTreeSet::new();
        for step in 0..ops {
            // Grow, then drain.
            let ins_weight = if step < ops / 2 { 75 } else { 35 };
            let r = rng.below(100);
            let k = gen_key(&mut rng, d);
            if r < ins_weight {
                assert_eq!(s.insert(&k), model.insert(k));
            } else if r < 94 {
                assert_eq!(s.remove(&k), model.remove(&k));
            } else if r < 97 {
                assert_eq!(s.pop_first().map(Vec::from), model.pop_first());
            } else {
                assert_eq!(s.pop_last().map(Vec::from), model.pop_last());
            }
            s.as_map().check_invariants();
            assert_eq!((s.len(), s.is_empty()), (model.len(), model.is_empty()));
            assert_eq!(s.first(), model.first().map(|k| &k[..]));
            assert_eq!(s.last(), model.last().map(|k| &k[..]));

            let probe = gen_key(&mut rng, d);
            let found = model.contains(&probe);
            let rank = model.iter().filter(|k| **k < probe).count();
            assert_eq!(s.contains(&probe), found);
            assert_eq!(s.rank(&probe), if found { Ok(rank) } else { Err(rank) });
            assert_eq!(s.get_by_rank(rank), model.iter().nth(rank).map(|k| &k[..]));

            if step % 37 == 0 {
                assert!(drain_both_ends(&mut rng, s.iter()).into_iter().eq(&model));
                check_shortcuts(&mut rng, s.iter(), model.iter().map(|k| &k[..]));
                let got = drain_both_ends(&mut rng, s.range(&probe[..]..));
                assert!(got.into_iter().eq(model.iter().filter(|k| **k >= probe)));
                let got = drain_both_ends(&mut rng, s.range_by_rank(..rank));
                assert!(got.into_iter().eq(model.iter().take(rank)));
                // Rebuilt from its own keys, then taken apart.
                let copy: FbTreeSet = s.iter().collect();
                assert!(copy == s);
                let keys = model.iter().map(|k| Box::from(&k[..]));
                check_shortcuts(&mut rng, copy.clone().into_iter(), keys);
                let got = drain_both_ends(&mut rng, copy.into_iter());
                assert!(got.iter().map(|k| &k[..]).eq(model.iter().map(|k| &k[..])));
            }
        }
    }
}

/// Trait implementations that the differential tests do not go through.
#[test]
fn trait_impls() {
    let mut m = FbTreeMap::default();
    m.extend((0..200u64).map(|i| (i.to_be_bytes(), i)));
    for (k, v) in &mut m {
        assert_eq!(k, v.to_be_bytes());
        *v += 1;
    }
    assert!((&m).into_iter().map(|(_, v)| *v).eq(1..=200));
    // Equality covers the values.
    let mut other = m.clone();
    assert!(other == m);
    *other.get_mut(&7u64.to_be_bytes()).unwrap() = 0;
    assert!(other != m);
    // The clone of a half-consumed iterator yields the same rest.
    let (mut iter, mut keys, mut values) = (m.iter(), m.keys(), m.values());
    assert!(iter.next().is_some() && keys.next_back().is_some() && values.next().is_some());
    assert!(iter.clone().eq(iter) && keys.clone().eq(keys) && values.clone().eq(values));

    let mut s = FbTreeSet::default();
    s.extend(["b", "a", "c"]);
    assert_eq!(format!("{s:?}"), r#"{"a", "b", "c"}"#);
    let mut iter = (&s).into_iter();
    assert_eq!(iter.next(), Some(&b"a"[..]));
    assert!(iter.clone().eq(iter));
    s.clear();
    assert!(s.is_empty() && s == FbTreeSet::new());
}

/// Printing an iterator shows what it has not yielded yet, and does not advance
/// it. For the mutable ones, the references already handed out stay usable.
#[test]
fn iterators_print_the_rest() {
    let mut m: FbTreeMap<u8> = [("a", 1), ("b", 2), ("c", 3), ("d", 4)].into_iter().collect();
    let s: FbTreeSet = ["a", "b", "c"].into_iter().collect();
    let entries = r#"[("b", 2), ("c", 3)]"#;

    let mut it = m.iter();
    let _ends = (it.next(), it.next_back());
    assert_eq!(format!("{it:?}"), entries);
    assert_eq!(it.len(), 2);
    let mut it = m.keys();
    it.next();
    assert_eq!(format!("{it:?}"), r#"["b", "c", "d"]"#);
    let mut it = m.values();
    it.next();
    assert_eq!(format!("{it:?}"), "[2, 3, 4]");

    let mut it = m.iter_mut();
    let (Some((_, first)), Some((_, last))) = (it.next(), it.next_back()) else {
        panic!("the map has four entries");
    };
    assert_eq!(format!("{it:?}"), entries);
    std::mem::swap(first, last);
    assert_eq!(it.next().map(|(_, v)| *v), Some(2));
    let mut it = m.values_mut();
    let first = it.next().unwrap();
    assert_eq!(format!("{it:?}"), "[2, 3, 1]");
    *first += 1;

    let mut it = m.into_iter();
    let _ends = (it.next(), it.next_back());
    assert_eq!(format!("{it:?}"), entries);
    assert_eq!(it.count(), 2);

    let mut it = s.iter();
    it.next();
    assert_eq!(format!("{it:?}"), r#"["b", "c"]"#);
    let mut it = s.into_iter();
    it.next_back();
    assert_eq!(format!("{it:?}"), r#"["a", "b"]"#);
}

/// A map of long-lived references can be used where one of shorter-lived ones is
/// asked for, like a `BTreeMap`, and so can its iterators. That this compiles is
/// the test. (`IterMut` must not allow it, see there.)
#[test]
fn types_are_covariant() {
    use feature_btree::iter::{IntoIter, Iter, Keys, Values};

    fn map<'a>(x: FbTreeMap<&'static str>) -> FbTreeMap<&'a str> {
        x
    }
    fn iter<'a>(x: Iter<'a, &'static str>) -> Iter<'a, &'a str> {
        x
    }
    fn keys<'a>(x: Keys<'a, &'static str>) -> Keys<'a, &'a str> {
        x
    }
    fn values<'a>(x: Values<'a, &'static str>) -> Values<'a, &'a str> {
        x
    }
    fn into_iter<'a>(x: IntoIter<&'static str>) -> IntoIter<&'a str> {
        x
    }

    let m = map([("a", "x"), ("b", "y")].into_iter().collect());
    assert_eq!(iter(m.iter()).count(), 2);
    assert_eq!(keys(m.keys()).last(), Some(&b"b"[..]));
    assert_eq!(values(m.values()).next(), Some(&"x"));
    assert_eq!(
        into_iter(m.into_iter()).next_back(),
        Some((Box::from(&b"b"[..]), "y"))
    );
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
        let leaves = count_nodes(up.as_map()).0;
        assert!(
            leaves <= n as usize / NODE_CAPACITY + 2,
            "ascending inserts left {leaves} leaves"
        );
        let leaves = count_nodes(down.as_map()).0;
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
#[cfg(not(fbtree_tiny_nodes))]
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
            let before = count_nodes(&m).0;
            m.insert(&0usize.to_be_bytes(), 0);
            splits += usize::from(count_nodes(&m).0 > before);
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

        // The owning iterator, while it skips entries: it stays usable.
        for back in [false, true] {
            let mut it = build().into_iter();
            assert!(panics(&mut || drop(if back {
                it.nth_back(n)
            } else {
                it.nth(n)
            })));
            assert_eq!(it.len(), if back { bad } else { n - 1 - bad });
            drop(it);
            assert_eq!(drops.take(), n, "skipping, value {bad} panics, back: {back}");
        }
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
    assert_eq!(m.range_by_rank(..=usize::MAX).count(), 3);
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
