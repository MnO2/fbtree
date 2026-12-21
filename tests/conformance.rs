//! Conformance against the Lean model.
//!
//! `lean/Main.lean` is an executable version of the model whose correctness is
//! proven in `lean/FbTree/Theorems.lean`. This test replays random operation
//! traces on both the Rust tree and the model and requires identical answers
//! *and identical tree shapes* (which keys sit in which node, at every level).
//!
//! The tests need the compiled model, so a plain `cargo test` reports them as
//! ignored. `scripts/verify.py lean` builds the model and runs them. By hand:
//!
//! ```text
//! (cd lean && lake build)
//! cargo test --test conformance -- --include-ignored
//! ```
//!
//! `FBTREE_LEAN_MODEL` can point at a model binary in another location.
//!
//! The trace format is documented at the top of `lean/Main.lean`.
#![cfg(not(miri))]

mod common;
use common::*;
use feature_btree::FbTreeSet;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

/// Lower-case hex, the key encoding of the trace format.
fn hex(k: &[u8]) -> String {
    k.iter().map(|b| format!("{b:02x}")).collect()
}

/// An optional key as the model prints it: `=<hex>` or `-`.
fn opt(k: Option<&[u8]>) -> String {
    match k {
        Some(k) => format!("={}", hex(k)),
        None => "-".to_string(),
    }
}

/// Path of the compiled Lean model. Panics if it has not been built: a test
/// that was asked for but compares nothing must not pass.
fn model_binary() -> PathBuf {
    let p = match std::env::var_os("FBTREE_LEAN_MODEL") {
        Some(p) => PathBuf::from(p),
        None => PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lean/.lake/build/bin/model"),
    };
    assert!(
        p.exists(),
        "Lean model binary not found; run `lake build` in lean/"
    );
    p
}

/// Builds a trace and the output the Rust implementation produces for it.
///
/// The operation mix shifts over four phases so that the tree first grows,
/// then churns, then drains. The tree shape is recorded every `shape_every`
/// steps and after the last one.
fn make_trace(seed: u64, d: Dist, ops: usize, shape_every: usize) -> (String, Vec<String>) {
    let mut rng = Rng(seed);
    let mut set = FbTreeSet::new();
    let mut trace = format!("B {}\n", feature_btree::NODE_CAPACITY);
    let mut expected = Vec::new();
    for step in 0..ops {
        let phase = step * 4 / ops;
        let ins_weight = [75, 45, 50, 12][phase];
        let r = rng.below(100);
        let k = gen_key(&mut rng, d);
        if r < ins_weight {
            trace += &format!("i {}\n", hex(&k));
            expected.push((set.insert(&k) as u8).to_string());
        } else if r < 80 {
            trace += &format!("d {}\n", hex(&k));
            expected.push((set.remove(&k) as u8).to_string());
        } else if r < 84 {
            // delete a key that is certainly present
            if let Some(k) = set
                .get_by_rank(rng.below(set.len().max(1) as u64) as usize)
                .map(<[u8]>::to_vec)
            {
                trace += &format!("d {}\n", hex(&k));
                expected.push((set.remove(&k) as u8).to_string());
            }
        } else if r < 87 {
            trace += "pf\n";
            expected.push(opt(set.pop_first().as_deref()));
        } else if r < 90 {
            trace += "pl\n";
            expected.push(opt(set.pop_last().as_deref()));
        } else if r < 94 {
            trace += &format!("g {}\n", hex(&k));
            expected.push((set.contains(&k) as u8).to_string());
        } else if r < 97 {
            trace += &format!("r {}\n", hex(&k));
            expected.push(match set.rank(&k) {
                Ok(i) | Err(i) => i.to_string(),
            });
        } else {
            let i = rng.below(set.len() as u64 + 2) as usize;
            trace += &format!("s {i}\n");
            expected.push(opt(set.get_by_rank(i)));
        }
        if step % shape_every == 0 || step + 1 == ops {
            trace += "shape\n";
            expected.push(set.as_map().debug_shape());
        }
    }
    set.as_map().check_invariants();
    (trace, expected)
}

/// Feeds `trace` to the Lean model and returns its output lines. The trace is
/// written from a second thread so that a full pipe cannot deadlock the test.
fn run_model(bin: &PathBuf, trace: &str) -> Vec<String> {
    let mut child = Command::new(bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("failed to start the Lean model");
    let mut stdin = child.stdin.take().unwrap();
    let trace = trace.to_owned();
    let writer = std::thread::spawn(move || stdin.write_all(trace.as_bytes()).unwrap());
    let out = child.wait_with_output().unwrap();
    writer.join().unwrap();
    assert!(out.status.success(), "the Lean model crashed");
    String::from_utf8(out.stdout)
        .unwrap()
        .lines()
        .map(str::to_owned)
        .collect()
}

/// Runs `trace` on the model and requires exactly the `expected` output.
fn compare(bin: &PathBuf, trace: &str, expected: &[String], what: &str) {
    let got = run_model(bin, trace);
    assert_eq!(got.len(), expected.len(), "output length differs ({what})");
    for (n, (g, e)) in got.iter().zip(expected).enumerate() {
        assert!(
            g == e,
            "{what}: output line {n} differs\n  lean: {g}\n  rust: {e}"
        );
    }
}

/// Whole-tree conformance: every answer and every recorded tree shape must
/// match the model, on three seeds for each of the seven key distributions.
#[test]
#[ignore = "needs the Lean model, see scripts/verify.py"]
fn rust_matches_lean_model() {
    let bin = model_binary();
    let tiny = cfg!(fbtree_tiny_nodes);
    let (ops, shape_every) = if tiny { (4000, 5) } else { (9000, 150) };
    let mut traces = 0;
    let mut lines = 0;
    for (i, d) in ALL_DISTS.iter().enumerate() {
        for seed in 0..3u64 {
            let (trace, expected) = make_trace(77_000 + 100 * i as u64 + seed, *d, ops, shape_every);
            compare(&bin, &trace, &expected, &format!("{d:?} seed {seed}"));
            traces += 1;
            lines += expected.len();
        }
    }
    eprintln!(
        "conformance: {traces} traces, {lines} compared outputs, fanout {}",
        feature_btree::NODE_CAPACITY
    );
}

/// Whole-tree conformance on sequential keys, where the splits at the two ends
/// of a level decide the shape of the tree. Random keys seldom cause one, and
/// at fanout 60 hardly ever above the leaves.
#[test]
#[ignore = "needs the Lean model, see scripts/verify.py"]
fn rust_matches_lean_model_at_both_ends() {
    #[derive(Clone, Copy)]
    enum Op {
        Insert(u32),
        PopFirst,
        PopLast,
    }
    use Op::*;

    let bin = model_binary();
    let b = feature_btree::NODE_CAPACITY as u32;
    // More keys than fit below a single inner node: at least three levels.
    let n = (b * b + 3 * b).max(300);
    let mut ops = Vec::new();
    ops.extend((1..=n).rev().map(Insert));
    ops.extend([Insert(0), PopFirst].repeat(40));
    ops.extend((n + 1..=2 * n).map(Insert));
    ops.extend([Insert(u32::MAX), PopLast].repeat(40));
    // Down to the nodes that the ascending inserts filled completely, and churn
    // at the front once more.
    ops.extend([PopFirst].repeat(n as usize));
    ops.extend([Insert(0), PopFirst].repeat(40));
    ops.extend([PopFirst, PopLast, PopLast].repeat((n as usize).div_ceil(3)));

    let mut set = FbTreeSet::new();
    let mut trace = format!("B {b}\n");
    let mut expected = Vec::new();
    let mut height = 0;
    for (step, op) in ops.iter().enumerate() {
        match *op {
            Insert(k) => {
                let k = k.to_be_bytes();
                trace += &format!("i {}\n", hex(&k));
                expected.push((set.insert(&k) as u8).to_string());
            }
            PopFirst => {
                trace += "pf\n";
                expected.push(opt(set.pop_first().as_deref()));
            }
            PopLast => {
                trace += "pl\n";
                expected.push(opt(set.pop_last().as_deref()));
            }
        }
        height = height.max(set.as_map().height());
        if step % (n as usize / 8 + 1) == 0 {
            trace += "shape\n";
            expected.push(set.as_map().debug_shape());
        }
    }
    set.as_map().check_invariants();
    assert!(height >= 3 && set.is_empty());
    compare(&bin, &trace, &expected, "sequential keys");
}

/// Length of the longest common prefix, written naively on purpose: it must
/// not share code with the implementation under test.
fn lcp(a: &[u8], b: &[u8]) -> usize {
    a.iter().zip(b).take_while(|(x, y)| x == y).count()
}

/// The node search itself (`search` + `child_hint` in `src/node.rs`) against
/// `FbTree.search` / `FbTree.childHint`, the functions `search_spec` and
/// `childHint_valid` are proved about. Every field of the result is compared.
#[test]
#[ignore = "needs the Lean model, see scripts/verify.py"]
fn rust_search_matches_lean_search() {
    let bin = model_binary();
    let mut rng = Rng(4242);
    let mut trace = String::new();
    let mut expected = Vec::new();
    let cases = 6000;
    for case in 0..cases {
        let d = ALL_DISTS[case % ALL_DISTS.len()];
        // A node: up to NODE_CAPACITY distinct sorted keys.
        let want = rng.below(feature_btree::NODE_CAPACITY as u64 + 1) as usize;
        let mut keys: Vec<Vec<u8>> = (0..want * 2).map(|_| gen_key(&mut rng, d)).collect();
        keys.sort();
        keys.dedup();
        keys.truncate(want);
        // Any prefix length up to the longest common prefix is a legal node state.
        let max_p = match keys.as_slice() {
            [] => 0,
            [only] => only.len(),
            [first, .., last] => lcp(first, last),
        };
        let p = rng.below(max_p as u64 + 1) as usize;
        // Probe: a fresh key, an existing key, or an existing key perturbed at the end.
        let mut probe = gen_key(&mut rng, d);
        if !keys.is_empty() && rng.below(3) > 0 {
            probe = keys[rng.below(keys.len() as u64) as usize].clone();
            match rng.below(4) {
                0 => probe.push(0),
                1 => {
                    probe.pop();
                }
                2 => {
                    if let Some(b) = probe.last_mut() {
                        *b = b.wrapping_add(1);
                    }
                }
                _ => {}
            }
        }
        // Any hint not exceeding the verified agreement with the prefix is valid;
        // once the whole prefix agrees, any larger hint is valid too.
        let agree = keys.first().map_or(0, |k0| lcp(&probe, &k0[..p]));
        let max_q = if agree == p { p + 6 } else { agree };
        let q = rng.below(max_q as u64 + 1) as usize;

        let refs: Vec<&[u8]> = keys.iter().map(|k| &k[..]).collect();
        let got = feature_btree::search_probe(&refs, p, &probe, q);
        // Independent of Lean: the result must be the plain lower bound.
        assert_eq!(got.idx, keys.iter().filter(|k| k[..] < probe[..]).count());
        assert_eq!(got.eq, keys.contains(&probe));
        assert_eq!(
            got.prefix_ok,
            keys.first().map_or(true, |k0| probe.starts_with(&k0[..p]))
        );
        for (k, &h) in keys.iter().zip(&got.hints) {
            let m = h.min(k.len());
            assert!(probe.len() >= m && probe[..m] == k[..m], "unsound hint");
        }

        let keys_arg = if keys.is_empty() {
            "-".to_string()
        } else {
            keys.iter()
                .map(|k| format!("x{}", hex(k)))
                .collect::<Vec<_>>()
                .join(",")
        };
        trace += &format!("S {p} {q} x{} {keys_arg}\n", hex(&probe));
        let hints: Vec<String> = got.hints.iter().map(|h| h.to_string()).collect();
        expected.push(format!(
            "{} {} {} {} {}",
            got.idx,
            got.eq as u8,
            got.prefix_ok as u8,
            got.feat,
            hints.join(",")
        ));
    }
    let got = run_model(&bin, &trace);
    assert_eq!(got.len(), expected.len());
    for (n, (g, e)) in got.iter().zip(&expected).enumerate() {
        assert!(g == e, "search case {n} differs\n  lean: {g}\n  rust: {e}");
    }
    eprintln!(
        "search conformance: {cases} nodes, fanout {}",
        feature_btree::NODE_CAPACITY
    );
}
