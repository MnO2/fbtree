//! What the tree costs, in things that can be counted: allocations and nodes.
//! Unlike timings, these numbers are the same on every run and every machine.
//!
//! How full sequential inserts leave the nodes, and how often churn at the
//! front splits one, is tested in `model.rs`; that inserts keep the node
//! prefixes as long as possible, in `src/debug.rs`.

#[path = "common/alloc.rs"]
mod alloc;
mod common;
use alloc::{live, made};
use common::*;
use feature_btree::{FbTreeMap, NODE_CAPACITY};

/// A map holds one allocation per entry and one per node, and nothing else, at
/// any time. A node that is unlinked but not freed shows up at once, and one
/// that is freed with the wrong size when the map is gone.
#[test]
fn every_allocation_is_an_entry_or_a_node() {
    for (i, d) in ALL_DISTS.into_iter().enumerate() {
        let mut rng = Rng(900 + i as u64);
        let steps = 2000;
        let keys: Vec<_> = (0..steps).map(|_| gen_key(&mut rng, d)).collect();
        let before = live();
        let mut m = FbTreeMap::new();
        for (step, k) in keys.iter().enumerate() {
            // Grow, then drain.
            let ins_weight = if step < steps / 2 { 75 } else { 30 };
            let r = rng.below(100);
            if r < ins_weight {
                m.insert(k, step);
            } else if r < 85 {
                m.remove(k);
            } else if r < 93 {
                drop(m.pop_first());
            } else {
                drop(m.pop_last());
            }
            let (leaves, inner) = count_nodes(&m);
            assert_eq!(
                live().0 - before.0,
                (m.len() + leaves + inner) as isize,
                "{d:?}, step {step}"
            );
            if step % 100 == 0 {
                let before = live();
                drop(m.clone());
                assert_eq!(live(), before, "{d:?}, step {step}: dropping a map leaks");
                let mut it = m.clone().into_iter();
                drop((it.next(), it.next_back()));
                drop(it);
                assert_eq!(live(), before, "{d:?}, step {step}: dropping IntoIter leaks");
            }
        }
        while m.pop_first().is_some() {}
        assert_eq!(live(), before, "{d:?}: an empty map holds memory");
    }
}

/// Nodes that become small must merge. Otherwise the tree would keep the size
/// it once had.
#[test]
fn removals_do_not_leave_a_trail_of_small_nodes() {
    // In ascending order, so that every leaf is full.
    let n = 300 * NODE_CAPACITY;
    let mut m: FbTreeMap<()> = (0..n).map(|i| (i.to_be_bytes(), ())).collect();
    let (full, _) = count_nodes(&m);
    assert_eq!(full, 300);
    // Take one key from each leaf in turn, so that they all shrink together and
    // no node ever has a neighbour that is much smaller than itself.
    let keep = NODE_CAPACITY.div_ceil(10);
    for offset in keep..NODE_CAPACITY {
        for i in (offset..n).step_by(NODE_CAPACITY) {
            assert!(m.remove(&i.to_be_bytes()).is_some());
        }
    }
    m.check_invariants();
    assert_eq!(m.len(), 300 * keep);
    let (leaves, _) = count_nodes(&m);
    println!("{leaves} leaves for {} keys", m.len());
    assert!(m.len() * 5 >= leaves * NODE_CAPACITY * 2, "less than 40% full");
}

/// The owning iterator hands out copies of the keys. It must not make one for an
/// entry that it leaves out, but it has to free that entry.
#[test]
fn owning_iterator_copies_only_the_keys_it_returns() {
    type IntoIter = feature_btree::iter::IntoIter<usize>;
    type Item = (Box<[u8]>, usize);

    let n = 5 * NODE_CAPACITY;
    let m: FbTreeMap<usize> = (0..n).map(|i| (i.to_be_bytes(), i)).collect();
    let check = |what: &str, want: Option<usize>, take: &dyn Fn(IntoIter) -> Option<Item>| {
        let before = live();
        let it = m.clone().into_iter();
        let copies = made();
        let got = take(it);
        assert_eq!(made() - copies, usize::from(want.is_some()), "{what}");
        assert_eq!(got.map(|(_, v)| v), want, "{what}");
        assert_eq!(live(), before, "{what} leaks");
    };
    check("last", Some(n - 1), &|it| it.last());
    check("min", Some(0), &|it| it.min());
    check("max", Some(n - 1), &|it| it.max());
    check("nth", Some(n - 2), &|mut it| it.nth(n - 2));
    check("nth_back", Some(1), &|mut it| it.nth_back(n - 2));
    check("nth past the end", None, &|mut it| it.nth(n));
    check("nth_back past the end", None, &|mut it| it.nth_back(n));
    check("count", None, &|it| {
        assert_eq!(it.count(), n);
        None
    });
}
