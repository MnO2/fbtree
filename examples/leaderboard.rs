//! A leaderboard in the style of a Valkey / Redis sorted set.
//!
//! ```text
//! cargo run --example leaderboard
//! ```
//!
//! The ordered index is an [`FbTreeSet`] whose keys are
//! `score (8 bytes, big-endian) ++ player name`. Big-endian integers sort like
//! the numbers they encode, so the byte order of the keys is "by score, then
//! by name". Because the tree keeps subtree sizes, "what is this player's
//! position?" and "who is at position 100?" are `O(log n)` descents, not
//! scans.

use feature_btree::FbTreeSet;
use std::collections::HashMap;

#[derive(Default)]
struct Leaderboard {
    /// `score ++ name`, ordered.
    index: FbTreeSet,
    /// Current score of every player, needed to rebuild their index key.
    scores: HashMap<String, u64>,
}

/// The index key of a player.
fn key(score: u64, name: &str) -> Vec<u8> {
    let mut k = score.to_be_bytes().to_vec();
    k.extend_from_slice(name.as_bytes());
    k
}

/// Splits an index key back into `(score, name)`.
fn decode(key: &[u8]) -> (u64, &str) {
    let (score, name) = key.split_at(8);
    let score = u64::from_be_bytes(score.try_into().expect("8 score bytes"));
    (score, std::str::from_utf8(name).expect("names are UTF-8"))
}

impl Leaderboard {
    /// Sets the score of `name`, replacing any previous score.
    fn set(&mut self, name: &str, score: u64) {
        if let Some(old) = self.scores.insert(name.to_owned(), score) {
            self.index.remove(&key(old, name));
        }
        self.index.insert(&key(score, name));
    }

    /// Position of `name` counted from the top (0 is the highest score).
    fn position(&self, name: &str) -> Option<usize> {
        let score = *self.scores.get(name)?;
        // `rank` counts the keys below this one, i.e. the players behind.
        let behind = self.index.rank(&key(score, name)).ok()?;
        Some(self.index.len() - 1 - behind)
    }

    /// The `n` best players, best first.
    fn top(&self, n: usize) -> impl Iterator<Item = (u64, &str)> {
        self.index.iter().rev().take(n).map(decode)
    }

    /// Players with `lo <= score <= hi`, lowest first.
    fn with_scores(&self, lo: u64, hi: u64) -> impl Iterator<Item = (u64, &str)> {
        // Every key with score `s` starts with the 8 bytes of `s`, so it is
        // `>=` those 8 bytes alone and `<` the 8 bytes of `s + 1`.
        let start = lo.to_be_bytes();
        let range = match hi.checked_add(1) {
            Some(end) => self.index.range(start..end.to_be_bytes()),
            None => self.index.range(start..),
        };
        range.map(decode)
    }

    /// `name` with up to `k` neighbours on either side, best first.
    fn around(&self, name: &str, k: usize) -> impl Iterator<Item = (u64, &str)> {
        let rank = self
            .scores
            .get(name)
            .and_then(|&score| self.index.rank(&key(score, name)).ok());
        // An unknown player yields the empty rank range `0..0`.
        let range = match rank {
            Some(r) => r.saturating_sub(k)..r.saturating_add(k + 1),
            None => 0..0,
        };
        self.index.range_by_rank(range).rev().map(decode)
    }
}

fn main() {
    let mut board = Leaderboard::default();

    // 100,000 generated players with pseudo-random scores ...
    let mut state = 0x9E37_79B9_7F4A_7C15u64;
    for i in 0..100_000 {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        board.set(&format!("bot-{i:05}"), (state >> 44) % 1_000_000);
    }
    // ... and a few we care about.
    board.set("alice", 999_990);
    board.set("bob", 500_000);
    board.set("carol", 500_000);
    println!("{} players", board.index.len());

    println!("\ntop 3:");
    for (place, (score, name)) in board.top(3).enumerate() {
        println!("  #{} {name:<10} {score}", place + 1);
    }

    println!("\nbob is at position {}", board.position("bob").unwrap() + 1);
    println!("around bob:");
    for (score, name) in board.around("bob", 2) {
        println!("  {name:<10} {score}");
    }

    let n = board.with_scores(499_990, 500_010).count();
    println!("\n{n} players scored between 499,990 and 500,010");

    // A score update is a remove plus an insert on the index.
    let before = board.position("bob").unwrap();
    board.set("bob", 999_999);
    let after = board.position("bob").unwrap();
    println!(
        "\nbob scores 999,999 and climbs from #{} to #{}",
        before + 1,
        after + 1
    );
    assert!(after < before);
    assert_eq!(board.top(1).next().map(|(_, name)| name), Some("bob"));
}
