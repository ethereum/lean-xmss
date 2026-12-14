//! Signatures without a secret key, and the search for a digest.
//!
//! Because the message digest `D = Keccak(R || P || root || FRAME || M || BE_32(e))` binds the
//! public key's `root`, a signature without a secret key is built from chain starts
//! (`OneTimeKey`): the chain ends, leaf and path fold give `reached_root` before any digest is
//! chosen, then `pk.root` is fixed (to `reached_root` for a valid or codeword-only case, or to
//! another root for a root-only rejection), then `search_randomizer` or `search_message` finds
//! a digest with that `pk.root` fixed, and finally each chain is opened to its digit.

use std::array;
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;

use crate::bytes::labeled;
use crate::scheme::{
    self, CHAINS, Digest, HEIGHT, Key, LAST_POSITION, LeafIndex, Message, N, PublicParam,
    Randomizer, Searched, Signature, TARGET_SUM, Trials,
};
use crate::threads;

/// 20 bytes drawn from a label.
pub fn drawn(label: &str) -> Digest {
    labeled(label)[..N].try_into().unwrap()
}

/// 32 siblings drawn from a label.
pub fn drawn_path(label: &str) -> [Digest; HEIGHT] {
    array::from_fn(|level| drawn(&format!("{label} sibling {level}")))
}

/// The chains of a one-time key, from starts that aren't a secret.
#[derive(Clone, Debug)]
pub struct OneTimeKey {
    pub param: PublicParam,
    pub leaf: LeafIndex,
    /// The value of each chain at position 0.
    pub starts: [Digest; CHAINS],
}

impl OneTimeKey {
    /// The one-time key at `leaf` under `param` whose starts are drawn from `label`.
    pub fn drawn(label: &str, param: &PublicParam, leaf: LeafIndex) -> Self {
        Self {
            param: *param,
            leaf,
            starts: array::from_fn(|chain| drawn(&format!("{label} chain start {chain}"))),
        }
    }

    /// The value of a chain at a position.
    pub fn value(&self, chain: usize, position: usize) -> Digest {
        scheme::chain(
            &self.param,
            self.leaf,
            chain,
            0,
            position,
            self.starts[chain],
        )
    }

    /// The leaf of the tree for this one-time key, which hashes the ends of its chains.
    pub fn leaf_hash(&self) -> Digest {
        let ends = array::from_fn(|chain| self.value(chain, LAST_POSITION));
        scheme::leaf_hash(&self.param, self.leaf, &ends)
    }

    /// The leaf hash and all 32 Merkle nodes from level 1 to 32 reached by folding `path`.
    /// Depends only on `starts`, `param`, `leaf` and `path`, not on any digest.
    pub fn path_trace(&self, path: &[Digest; HEIGHT]) -> (Digest, [Digest; HEIGHT]) {
        let leaf = self.leaf_hash();
        let mut nodes = [[0; N]; HEIGHT];
        let mut node = leaf;
        for (level, sibling) in path.iter().enumerate() {
            let children = match (self.leaf >> level) & 1 {
                0 => [node, *sibling],
                _ => [*sibling, node],
            };
            let index = (u64::from(self.leaf) >> (level + 1)) as u32;
            node = scheme::node(&self.param, level + 1, index, &children);
            nodes[level] = node;
        }
        (leaf, nodes)
    }

    /// The root reached by folding `path`, without wrapping in a public key.
    pub fn root(&self, path: &[Digest; HEIGHT]) -> Digest {
        self.path_trace(path).1[HEIGHT - 1]
    }

    /// The root reached by folding `path` when the two children at `swapped_level` (1..=32) are
    /// hashed in the opposite order.
    pub fn root_with_swap(&self, path: &[Digest; HEIGHT], swapped_level: usize) -> Digest {
        let (leaf, nodes) = self.path_trace(path);
        let mut node = match swapped_level {
            1 => leaf,
            level => nodes[level - 2],
        };
        for at in swapped_level..=HEIGHT {
            let sibling = path[at - 1];
            let right = (self.leaf >> (at - 1)) & 1 == 1;
            let children = match right != (at == swapped_level) {
                true => [sibling, node],
                false => [node, sibling],
            };
            let index = (u64::from(self.leaf) >> at) as u32;
            node = scheme::node(&self.param, at, index, &children);
        }
        node
    }

    /// The key under which this one-time key is at its leaf, with `path` as the siblings above
    /// it. It doesn't depend on any message.
    pub fn key(&self, path: &[Digest; HEIGHT]) -> Key {
        scheme::key_of(&self.root(path), &self.param)
    }

    /// Opens each chain to its digit of the digest computed under `pk_root`. When `pk_root` is
    /// `self.root(path)`, the signature reaches `pk_root` (verifying if the digest is a codeword,
    /// or failing codeword alone if not). When `pk_root` is another root and the digest is a
    /// codeword, the signature fails the root comparison alone.
    pub fn sign_for(
        &self,
        pk_root: &Digest,
        message: &Message,
        randomizer: &Randomizer,
        path: &[Digest; HEIGHT],
    ) -> Signature {
        let digest = scheme::message_digest(randomizer, &self.param, pk_root, self.leaf, message);
        scheme::opened(&self.key(path), self.leaf, &digest);
        let digits = scheme::digits(&digest);
        Signature {
            randomizer: *randomizer,
            values: array::from_fn(|chain| self.value(chain, usize::from(digits[chain]))),
            path: *path,
        }
    }
}

/// What a search looks for in a 20-byte digest: the sum of its 80 digits, the bits that it has
/// under a mask, and a byte that it has somewhere.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pattern {
    sum: usize,
    mask: Digest,
    bits: Digest,
    byte: Option<u8>,
}

impl Pattern {
    /// A codeword.
    pub const CODEWORD: Self = Self::sum(TARGET_SUM);

    /// A digest whose digits sum to `sum`.
    pub const fn sum(sum: usize) -> Self {
        assert!(sum <= LAST_POSITION * CHAINS, "no digest has that sum");
        Self {
            sum,
            mask: [0; N],
            bits: [0; N],
            byte: None,
        }
    }

    /// The same, requiring chain `chain` (0..80) to have MSB-first base-4 digit `digit` (0..4).
    pub const fn with_digit(mut self, chain: usize, digit: u8) -> Self {
        assert!(chain < CHAINS && digit < 4, "bad chain or digit");
        let shift = 6 - 2 * (chain % 4);
        let byte = chain / 4;
        self.mask[byte] |= 3 << shift;
        self.bits[byte] = (self.bits[byte] & !(3 << shift)) | (digit << shift);
        self
    }

    /// The same, for a digest that also has `byte` as one of its 20 bytes.
    pub const fn with_byte(self, byte: u8) -> Self {
        Self {
            byte: Some(byte),
            ..self
        }
    }

    #[inline]
    pub fn fits(&self, digest: &Digest) -> bool {
        if digit_sum(digest) != self.sum {
            return false;
        }
        for i in 0..N {
            if digest[i] & self.mask[i] != self.bits[i] {
                return false;
            }
        }
        self.byte.is_none_or(|byte| digest.contains(&byte))
    }
}

/// The sum of the 80 digits of a 20-byte digest. Each 2-bit digit contributes its low bit plus
/// twice its high bit, regardless of digit order within each byte.
#[inline]
pub fn digit_sum(digest: &Digest) -> usize {
    const LOW128: u128 = u128::MAX / 3;
    const LOW32: u32 = u32::MAX / 3;
    let first = u128::from_le_bytes(digest[..16].try_into().unwrap());
    let tail = u32::from_le_bytes(digest[16..].try_into().unwrap());
    ((first & LOW128).count_ones()
        + 2 * (first & !LOW128).count_ones()
        + (tail & LOW32).count_ones()
        + 2 * (tail & !LOW32).count_ones()) as usize
}

/// The first randomizer from `first` on with which the digest of `message` fits `pattern`, at
/// `leaf` under `(root, param)`. Trials advance by 160-bit big-endian addition.
pub fn search_randomizer(
    param: &PublicParam,
    root: &Digest,
    leaf: LeafIndex,
    message: &Message,
    first: &Randomizer,
    pattern: Pattern,
) -> Randomizer {
    let trials = Trials::new(param, root, leaf, message, first, Searched::Randomizer);
    let counter = least(&trials, first, pattern, threads::cores());
    scheme::be160_add(first, counter)
}

/// The first message from `first` on whose digest with `randomizer` fits `pattern`. For a case
/// that fixes its randomizer. The second 20-byte half of the 40-byte message is searched, and
/// the first 20 bytes stay fixed.
pub fn search_message(
    param: &PublicParam,
    root: &Digest,
    leaf: LeafIndex,
    first: &Message,
    randomizer: &Randomizer,
    pattern: Pattern,
) -> Message {
    let trials = Trials::new(param, root, leaf, first, randomizer, Searched::MessageEnd);
    let end: Digest = first[N..].try_into().unwrap();
    let counter = least(&trials, &end, pattern, threads::cores());
    let mut message = *first;
    message[N..].copy_from_slice(&scheme::be160_add(&end, counter));
    message
}

/// Trials hashed per batch.
const BATCH: usize = 64;
/// Counters that a thread takes at once.
const CHUNK: u64 = 16 * BATCH as u64;
/// Fixture search cap (`2^36`, separate from `scheme::ATTEMPTS = 2^32`).
pub const LIMIT: u64 = 1 << 36;

/// The least counter `c < limit` for which the digest of `be160_add(first, c)` fits `pattern`,
/// or `None` if exhausted.
///
/// Threads take ordered disjoint chunks and none stops before every chunk below `best` has been
/// searched, so the result is independent of thread count.
pub fn try_least(
    trials: &Trials,
    first: &Digest,
    pattern: Pattern,
    threads: usize,
    limit: u64,
) -> Option<u64> {
    let next = AtomicU64::new(0);
    let best = AtomicU64::new(u64::MAX);
    thread::scope(|s| {
        for _ in 0..threads.max(1) {
            s.spawn(|| {
                loop {
                    let from = next.fetch_add(CHUNK, Ordering::Relaxed);
                    // `best` only goes down, and chunks after this one start higher.
                    if from >= best.load(Ordering::Relaxed) || from >= limit {
                        break;
                    }
                    let end = from.saturating_add(CHUNK).min(limit);
                    if let Some(hit) = least_in_range(trials, first, pattern, from, end) {
                        best.fetch_min(hit, Ordering::Relaxed);
                    }
                }
            });
        }
    });
    let best = best.into_inner();
    (best < limit).then_some(best)
}

fn least(trials: &Trials, first: &Digest, pattern: Pattern, threads: usize) -> u64 {
    try_least(trials, first, pattern, threads, LIMIT)
        .unwrap_or_else(|| panic!("no digest fits in {LIMIT} trials"))
}

/// The least counter in `[from, end)` whose digest fits `pattern`, if any does.
fn least_in_range(
    trials: &Trials,
    first: &Digest,
    pattern: Pattern,
    from: u64,
    end: u64,
) -> Option<u64> {
    let (mut values, mut digests) = ([[0; N]; BATCH], [[0; N]; BATCH]);
    let mut start = from;
    while start < end {
        let count = (end - start).min(BATCH as u64) as usize;
        for (j, val) in values.iter_mut().enumerate().take(count) {
            *val = scheme::be160_add(first, start + j as u64);
        }
        trials.digests(&values[..count], &mut digests[..count]);
        if let Some(hit) = digests[..count].iter().position(|d| pattern.fits(d)) {
            return Some(start + hit as u64);
        }
        start += count as u64;
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bytes::labeled_message;
    use crate::explain::{Check, agrees};

    const LEAVES: [LeafIndex; 4] = [0, 0xffff_ffff, 0xa5c3_7e19, 0x0000_0100];

    fn least_one_by_one(
        param: &PublicParam,
        root: &Digest,
        leaf: LeafIndex,
        message: &Message,
        first: &Randomizer,
        pattern: Pattern,
    ) -> u64 {
        (0u64..)
            .find(|&counter| {
                let randomizer = scheme::be160_add(first, counter);
                pattern.fits(&scheme::message_digest(
                    &randomizer,
                    param,
                    root,
                    leaf,
                    message,
                ))
            })
            .unwrap()
    }

    #[test]
    fn digit_sum_is_the_sum_of_the_digits() {
        assert_eq!(digit_sum(&[0; N]), 0);
        assert_eq!(digit_sum(&[0xff; N]), 240);
        for i in 0..200 {
            let digest = drawn(&format!("digit sum {i}"));
            let digits = scheme::digits(&digest);
            let sum: usize = digits.iter().map(|&digit| usize::from(digit)).sum();
            assert_eq!(digit_sum(&digest), sum);
        }
        for i in 0..CHAINS {
            for digit in 0..4u8 {
                let mut digest = [0u8; N];
                digest[i / 4] = digit << (6 - 2 * (i % 4));
                assert_eq!(digit_sum(&digest), usize::from(digit));
                let decoded = scheme::digits(&digest);
                assert_eq!(decoded[i], digit);
                assert!(decoded.iter().enumerate().all(|(j, &d)| j == i || d == 0));
            }
        }
    }

    #[test]
    fn be160_add_carries_and_wraps() {
        let mut base = [0xff; N];
        assert_eq!(scheme::be160_add(&base, 1), [0; N]);
        let mut expected = [0; N];
        expected[N - 1] = 1;
        assert_eq!(scheme::be160_add(&base, 2), expected);

        base[..4].copy_from_slice(&[0x00, 0x00, 0x00, 0x07]);
        let mut carried = [0; N];
        carried[3] = 0x08;
        assert_eq!(scheme::be160_add(&base, 1), carried);
    }

    #[test]
    fn a_search_gives_the_least_counter_on_any_number_of_threads() {
        let param = drawn("search parameter");
        let root = drawn("search root");
        let byte_0_5a = Pattern::sum(108)
            .with_digit(0, 1)
            .with_digit(1, 1)
            .with_digit(2, 2)
            .with_digit(3, 2);
        for (i, pattern) in [
            Pattern::sum(108),
            Pattern::sum(115),
            Pattern::sum(130),
            byte_0_5a,
            Pattern::CODEWORD,
        ]
        .into_iter()
        .enumerate()
        {
            for leaf in LEAVES {
                let message = labeled_message(&format!("search message {i} {leaf}"));
                let first = drawn(&format!("search randomizer {i} {leaf}"));
                let trials =
                    Trials::new(&param, &root, leaf, &message, &first, Searched::Randomizer);
                let one = least(&trials, &first, pattern, 1);
                for threads in [2, 3, 16, 64] {
                    assert_eq!(least(&trials, &first, pattern, threads), one);
                }
                assert_eq!(
                    one,
                    least_one_by_one(&param, &root, leaf, &message, &first, pattern)
                );
            }
        }
    }

    /// Tests search exhaustion and partial-chunk boundaries.
    #[test]
    fn search_respects_limit_and_reports_exhaustion() {
        let param = drawn("exhaust parameter");
        let root = drawn("exhaust root");
        let message = labeled_message("exhaust message");
        let first = drawn("exhaust randomizer");
        let pattern = Pattern::sum(130);
        let trials = Trials::new(&param, &root, 0, &message, &first, Searched::Randomizer);
        let hit = least_one_by_one(&param, &root, 0, &message, &first, pattern);
        assert!(hit > 0);
        assert_eq!(try_least(&trials, &first, pattern, 1, 0), None);
        assert_eq!(try_least(&trials, &first, pattern, 4, hit), None);
        assert_eq!(try_least(&trials, &first, pattern, 4, hit + 1), Some(hit));
        assert_eq!(try_least(&trials, &first, pattern, 1, hit + 1), Some(hit));
    }

    #[test]
    fn a_search_wraps_the_randomizer() {
        let param = drawn("wrap parameter");
        let root = drawn("wrap root");
        let mut first = [0xff; N];
        first[N - 1] = 0xfc; // 2^160 - 4
        let pattern = Pattern::sum(120);
        let (message, counter) = (0..)
            .map(|i| labeled_message(&format!("wrap message {i}")))
            .map(|message| {
                (
                    message,
                    least_one_by_one(&param, &root, 7, &message, &first, pattern),
                )
            })
            .find(|(_, counter)| *counter > 3)
            .unwrap();
        let found = search_randomizer(&param, &root, 7, &message, &first, pattern);
        let mut expected = [0; N];
        expected[N - 8..].copy_from_slice(&(counter - 4).to_be_bytes());
        assert_eq!(found, expected);
        assert!(pattern.fits(&scheme::message_digest(&found, &param, &root, 7, &message)));
    }

    #[test]
    fn from_chain_starts() {
        for leaf in LEAVES {
            let label = format!("from starts {leaf}");
            let param = drawn(&format!("{label} parameter"));
            let one_time = OneTimeKey::drawn(&label, &param, leaf);
            let path = drawn_path(&label);
            let root = one_time.root(&path);
            let key = scheme::key_of(&root, &param);
            let mut message = [0; scheme::MESSAGE_SIZE];
            message[..32].copy_from_slice(&scheme::hash(&key));
            let first = drawn(&format!("{label} randomizer"));
            let randomizer =
                search_randomizer(&param, &root, leaf, &message, &first, Pattern::CODEWORD);
            let signature = one_time.sign_for(&root, &message, &randomizer, &path);
            assert_eq!(
                agrees(&key, leaf, &message, &signature.to_bytes()).fails,
                [],
                "{label}"
            );
        }
    }

    #[test]
    fn a_digit_sum_off_by_one_fails_the_codeword_alone() {
        for sum in [TARGET_SUM - 1, TARGET_SUM + 1] {
            let label = format!("sum {sum}");
            let (param, leaf) = (drawn(&format!("{label} parameter")), 0x8000_0001);
            let one_time = OneTimeKey::drawn(&label, &param, leaf);
            let path = drawn_path(&label);
            let root = one_time.root(&path);
            let key = scheme::key_of(&root, &param);
            let message = labeled_message(&format!("{label} message"));
            let first = drawn(&format!("{label} randomizer"));
            let randomizer =
                search_randomizer(&param, &root, leaf, &message, &first, Pattern::sum(sum));
            let signature = one_time.sign_for(&root, &message, &randomizer, &path);
            let explained = agrees(&key, leaf, &message, &signature.to_bytes());
            assert_eq!(explained.fails, [Check::Codeword], "{label}");
            assert_eq!(explained.trace.unwrap().sum, sum);
        }
    }

    #[test]
    fn a_search_over_the_message() {
        for (name, randomizer) in [("zeros", [0x00; N]), ("ones", [0xff; N])] {
            let label = format!("message search {name}");
            let (param, leaf) = (drawn(&format!("{label} parameter")), 0x0102_0304);
            let one_time = OneTimeKey::drawn(&label, &param, leaf);
            let path = drawn_path(&label);
            let root = one_time.root(&path);
            let key = scheme::key_of(&root, &param);
            let first = labeled_message(&format!("{label} message"));
            let message =
                search_message(&param, &root, leaf, &first, &randomizer, Pattern::CODEWORD);
            assert_eq!(message[..N], first[..N]);
            assert_ne!(message[N..], first[N..]);
            let signature = one_time.sign_for(&root, &message, &randomizer, &path);
            assert_eq!(
                agrees(&key, leaf, &message, &signature.to_bytes()).fails,
                [],
                "{label}"
            );
        }
    }

    #[test]
    fn a_search_for_bits() {
        let pattern = Pattern::CODEWORD
            .with_digit(0, 0)
            .with_digit(1, 3)
            .with_digit(78, 2)
            .with_digit(79, 1);
        let (param, root, leaf) = (drawn("bits parameter"), drawn("bits root"), 0);
        let message = labeled_message("bits message");
        let randomizer = search_randomizer(&param, &root, leaf, &message, &drawn("bits"), pattern);
        let digits = scheme::digits(&scheme::message_digest(
            &randomizer,
            &param,
            &root,
            leaf,
            &message,
        ));
        assert_eq!((digits[0], digits[1], digits[78], digits[79]), (0, 3, 2, 1));
        assert_eq!(
            digits
                .iter()
                .map(|&digit| usize::from(digit))
                .sum::<usize>(),
            TARGET_SUM
        );
    }

    #[test]
    fn a_one_time_key_opens_each_chain_at_its_digit() {
        let (param, leaf) = (drawn("open parameter"), 0x5555_5555);
        let one_time = OneTimeKey::drawn("open", &param, leaf);
        for chain in [0, 1, 39, 79] {
            assert_eq!(one_time.value(chain, 0), one_time.starts[chain]);
            for position in 0..LAST_POSITION {
                let next = scheme::chain(
                    &param,
                    leaf,
                    chain,
                    position,
                    position + 1,
                    one_time.value(chain, position),
                );
                assert_eq!(one_time.value(chain, position + 1), next);
            }
        }
        let path = drawn_path("open");
        let root = one_time.root(&path);
        let message = labeled_message("open message");
        let randomizer = search_randomizer(
            &param,
            &root,
            leaf,
            &message,
            &drawn("open"),
            Pattern::CODEWORD,
        );
        let signature = one_time.sign_for(&root, &message, &randomizer, &path);
        let digits = scheme::digits(&scheme::message_digest(
            &randomizer,
            &param,
            &root,
            leaf,
            &message,
        ));
        for chain in 0..CHAINS {
            assert_eq!(
                signature.values[chain],
                one_time.value(chain, usize::from(digits[chain]))
            );
        }
    }
}
