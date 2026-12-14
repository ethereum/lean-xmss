//! Pure-Rust leanXMSS scheme (`n=20, h=32, w=4, v=80, T=160`, explicit `leaf_index`).
//!
//! Test-only implementation matching `formal/Scheme/Spec.lean` and `evm/xmss.py`.
//! `SecretKey::over` implements the pruned-key construction (`keygen_range`) from `evm/xmss.py`
//! with range-bound `P` and type-8 surrogate nodes outside the active leaf range.

use std::array;
use std::collections::BTreeMap;
use std::ops::RangeInclusive;
use std::sync::Mutex;

use crate::keccak::{self, OUT_LEN, RATE_LANES};
use crate::threads::parallel;

/// Bytes of a hash value, public parameter `P`, and randomizer `R`.
pub const N: usize = 20;
/// WOTS+C chains per one-time key.
pub const CHAINS: usize = 80;
/// Chain length `w` (2-bit digits `0..=3`).
pub const CHAIN_LEN: usize = 4;
/// Last position of a chain (`w - 1 = 3`).
pub const LAST_POSITION: usize = CHAIN_LEN - 1;
/// Target sum `T` of the 80 base-4 digits of a codeword.
pub const TARGET_SUM: usize = 160;
/// Merkle tree height `h` (`2^32` leaves).
pub const HEIGHT: usize = 32;
/// Total leaves in the full tree (`2^32`).
pub const LEAVES: u64 = 1u64 << HEIGHT;
/// Spec signing attempt cap (`2^32`, `formal/Scheme/Spec.lean:ATTEMPTS`).
pub const ATTEMPTS: u64 = 1u64 << 32;

/// Public key size (`root || P`): 40 bytes.
pub const KEY_SIZE: usize = 2 * N;
/// Message size: 40 bytes.
pub const MESSAGE_SIZE: usize = 40;
/// Signature size (`R || values[80] || path[32]`): 2,260 bytes.
pub const SIGNATURE_SIZE: usize = N + CHAINS * N + HEIGHT * N;

/// Offsets inside a 2,260-byte signature.
pub const RANDOMIZER_AT: usize = 0;
pub const VALUES_AT: usize = RANDOMIZER_AT + N;
pub const PATH_AT: usize = VALUES_AT + CHAINS * N;

/// Parameter-set tag and FIPS 205 message framing (`0x00 || 0x12 || CONTEXT`, 20 bytes).
pub const TAG: &[u8; 8] = b"leanXMSS";
pub const FRAME: [u8; 20] = *b"\x00\x12leanXMSS:h32w4T160";
/// Length of `R || P || root || FRAME || M || BE32(e)`: 124 bytes.
pub const DIGEST_INPUT_LEN: usize = 3 * N + FRAME.len() + MESSAGE_SIZE + 4;

/// FIPS 205 compressed address (`ADRSc`, 22 bytes) type bytes.
pub const ADRS_CHAIN: u8 = 0;
pub const ADRS_WOTS_PK: u8 = 1;
pub const ADRS_TREE: u8 = 2;
pub const ADRS_WOTS_PRF: u8 = 5;
pub const ADRS_SURROGATE: u8 = 8;
pub const ADRS_KEYS: u8 = 9;

pub type Digest = [u8; N];
pub type PublicParam = [u8; N];
pub type Randomizer = [u8; N];
pub type Key = [u8; KEY_SIZE];
pub type Message = [u8; MESSAGE_SIZE];
pub type Seed = [u8; 32];
pub type SkPrf = [u8; 32];
pub type LeafIndex = u32;
pub type Adrs = [u8; 22];

const _: () = assert!(
    KEY_SIZE == 40
        && MESSAGE_SIZE == 40
        && N == 20
        && CHAINS == 80
        && TARGET_SUM == 160
        && SIGNATURE_SIZE == 2260
        && RANDOMIZER_AT == 0
        && VALUES_AT == 20
        && PATH_AT == 1620
        && PATH_AT + HEIGHT * N == SIGNATURE_SIZE
        && DIGEST_INPUT_LEN == 124
);

/// Keccak-256.
pub fn hash(data: &[u8]) -> [u8; OUT_LEN] {
    keccak::keccak256(data)
}

/// SHAKE256.
pub fn shake256(parts: &[&[u8]], out: &mut [u8]) {
    keccak::shake256(parts, out);
}

/// First 20 bytes of Keccak-256 of `input`.
pub fn th_of(input: &[u8]) -> Digest {
    hash(input)[..N].try_into().unwrap()
}

/// 22-byte compressed address `ADRSc` at layer 0, tree 0.
#[inline]
pub fn adrs(typ: u8, keypair: u32, word2: u32, word3: u32) -> Adrs {
    let mut out = [0u8; 22];
    out[9] = typ;
    out[10..14].copy_from_slice(&keypair.to_be_bytes());
    out[14..18].copy_from_slice(&word2.to_be_bytes());
    out[18..22].copy_from_slice(&word3.to_be_bytes());
    out
}

/// Tweakable hash `Th(P, ADRS, x) = Keccak256(P || ADRS || x)[0..20]`.
#[inline]
pub fn th(param: &PublicParam, address: &Adrs, payload: &[u8]) -> Digest {
    keccak::keccak256_parts(&[param, address, payload])[..N]
        .try_into()
        .unwrap()
}

/// `(base + c) mod 2^160`, read big-endian.
#[inline]
pub fn be160_add(base: &Digest, c: u64) -> Digest {
    let (high, low) = base.split_first_chunk::<4>().unwrap();
    let (low, carry) = u128::from_be_bytes(*low.as_array().unwrap()).overflowing_add(c.into());
    let high = u32::from_be_bytes(*high).wrapping_add(carry.into());
    let mut out = [0u8; N];
    out[..4].copy_from_slice(&high.to_be_bytes());
    out[4..].copy_from_slice(&low.to_be_bytes());
    out
}

/// Root half (`pk[0..20]`) of a public key.
#[inline]
pub fn root_of(key: &Key) -> Digest {
    key[..N].try_into().unwrap()
}

/// Public parameter half (`pk[20..40]`) of a public key.
#[inline]
pub fn param_of(key: &Key) -> PublicParam {
    key[N..].try_into().unwrap()
}

/// Public key `root || P`.
#[inline]
pub fn key_of(root: &Digest, param: &PublicParam) -> Key {
    let mut key = [0u8; KEY_SIZE];
    key[..N].copy_from_slice(root);
    key[N..].copy_from_slice(param);
    key
}

/// A 2,260-byte signature (`R || values[80] || path[32]`, explicit leaf index).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signature {
    pub randomizer: Randomizer,
    /// The value of each chain at its opened digit position.
    pub values: [Digest; CHAINS],
    /// The sibling at each level of the Merkle path, from the leaf up.
    pub path: [Digest; HEIGHT],
}

impl Signature {
    pub fn from_bytes(bytes: &[u8; SIGNATURE_SIZE]) -> Self {
        let randomizer = bytes[RANDOMIZER_AT..VALUES_AT].try_into().unwrap();
        let values = array::from_fn(|i| {
            let at = VALUES_AT + i * N;
            bytes[at..at + N].try_into().unwrap()
        });
        let path = array::from_fn(|i| {
            let at = PATH_AT + i * N;
            bytes[at..at + N].try_into().unwrap()
        });
        Self {
            randomizer,
            values,
            path,
        }
    }

    /// `R || y_0 || ... || y_79 || pi_0 || ... || pi_31` (2,260 bytes).
    pub fn to_bytes(&self) -> [u8; SIGNATURE_SIZE] {
        let mut bytes = [0u8; SIGNATURE_SIZE];
        bytes[RANDOMIZER_AT..VALUES_AT].copy_from_slice(&self.randomizer);
        bytes[VALUES_AT..PATH_AT].copy_from_slice(self.values.as_flattened());
        bytes[PATH_AT..].copy_from_slice(self.path.as_flattened());
        bytes
    }
}

/// Exact hash input builders matching `formal/Scheme/Spec.lean`.
pub mod inputs {
    use super::{
        ADRS_CHAIN, ADRS_TREE, ADRS_WOTS_PK, CHAINS, DIGEST_INPUT_LEN, Digest, FRAME, LeafIndex,
        Message, PublicParam, Randomizer, adrs,
    };

    /// `R || P || root || FRAME || M || BE32(e)` (124 bytes).
    pub fn digest_array(
        randomizer: &Randomizer,
        param: &PublicParam,
        root: &Digest,
        leaf: LeafIndex,
        message: &Message,
    ) -> [u8; DIGEST_INPUT_LEN] {
        let mut out = [0u8; DIGEST_INPUT_LEN];
        out[0..20].copy_from_slice(randomizer);
        out[20..40].copy_from_slice(param);
        out[40..60].copy_from_slice(root);
        out[60..80].copy_from_slice(&FRAME);
        out[80..120].copy_from_slice(message);
        out[120..124].copy_from_slice(&leaf.to_be_bytes());
        out
    }

    pub fn digest(
        randomizer: &Randomizer,
        param: &PublicParam,
        root: &Digest,
        leaf: LeafIndex,
        message: &Message,
    ) -> Vec<u8> {
        digest_array(randomizer, param, root, leaf, message).to_vec()
    }

    /// `P || ADRS(CHAIN, e, chain, from) || value` (62 bytes).
    pub fn chain_step(
        param: &PublicParam,
        leaf: LeafIndex,
        chain: usize,
        from: usize,
        value: &Digest,
    ) -> Vec<u8> {
        let a = adrs(ADRS_CHAIN, leaf, chain as u32, from as u32);
        [&param[..], &a, value].concat()
    }

    /// `P || ADRS(WOTS_PK, e, 0, 0) || C_0 || ... || C_79` (1,642 bytes).
    pub fn leaf(param: &PublicParam, leaf: LeafIndex, ends: &[Digest; CHAINS]) -> Vec<u8> {
        let a = adrs(ADRS_WOTS_PK, leaf, 0, 0);
        [&param[..], &a, ends.as_flattened()].concat()
    }

    /// `P || ADRS(TREE, 0, level, index) || left || right` (82 bytes).
    pub fn node(param: &PublicParam, level: usize, index: u32, children: &[Digest; 2]) -> Vec<u8> {
        let a = adrs(ADRS_TREE, 0, level as u32, index);
        [&param[..], &a, children.as_flattened()].concat()
    }
}

/// `Keccak256(R || P || root || FRAME || M || BE32(e))[0..20]`.
pub fn message_digest(
    randomizer: &Randomizer,
    param: &PublicParam,
    root: &Digest,
    leaf: LeafIndex,
    message: &Message,
) -> Digest {
    let input = inputs::digest_array(randomizer, param, root, leaf, message);
    th_of(&input)
}

/// The 80 base-4 digits of a 20-byte digest, most significant 2-bit digit first in each byte.
#[inline]
pub fn digits(digest: &Digest) -> [u8; CHAINS] {
    array::from_fn(|i| (digest[i / 4] >> (6 - 2 * (i % 4))) & 3)
}

/// Walks chain `chain` of one-time key `leaf` from position `from` to position `to`.
pub fn chain(
    param: &PublicParam,
    leaf: LeafIndex,
    chain: usize,
    from: usize,
    to: usize,
    mut value: Digest,
) -> Digest {
    assert!(from <= to && to <= LAST_POSITION);
    let mut buf = [0u8; N + 22 + N];
    buf[..N].copy_from_slice(param);
    buf[N..N + 22].copy_from_slice(&adrs(ADRS_CHAIN, leaf, chain as u32, 0));
    for step in from..to {
        buf[N + 18..N + 22].copy_from_slice(&(step as u32).to_be_bytes());
        buf[N + 22..].copy_from_slice(&value);
        value = th_of(&buf);
    }
    value
}

/// Leaf hash `Th(P, ADRS(WOTS_PK, e, 0, 0), C_{0,3} || ... || C_{79,3})`.
pub fn leaf_hash(param: &PublicParam, leaf: LeafIndex, ends: &[Digest; CHAINS]) -> Digest {
    let a = adrs(ADRS_WOTS_PK, leaf, 0, 0);
    th(param, &a, ends.as_flattened())
}

/// Tree internal node `Th(P, ADRS(TREE, 0, level, index), left || right)`.
pub fn node(param: &PublicParam, level: usize, index: u32, children: &[Digest; 2]) -> Digest {
    let a = adrs(ADRS_TREE, 0, level as u32, index);
    th(param, &a, children.as_flattened())
}

/// Computes `wots_pk(P, S, e)` using 4-way batched Keccak across groups of 4 chains (`80 = 20*4`).
pub fn wots_pk(param: &PublicParam, seed: &Seed, leaf: LeafIndex) -> Digest {
    const STEP_LEN: usize = N + 22 + N;
    let starts = from_seed::chain_starts(param, seed, leaf);
    let mut ends = [[0u8; N]; CHAINS];
    let mut bufs = [[0u8; STEP_LEN]; 4];
    for buf in &mut bufs {
        buf[..N].copy_from_slice(param);
        buf[N..N + 22].copy_from_slice(&adrs(ADRS_CHAIN, leaf, 0, 0));
    }
    let mut out = [[0u8; N]; 4];
    for group in (0..CHAINS).step_by(4) {
        let mut vals = [
            starts[group],
            starts[group + 1],
            starts[group + 2],
            starts[group + 3],
        ];
        for (lane, buf) in bufs.iter_mut().enumerate() {
            buf[N + 14..N + 18].copy_from_slice(&((group + lane) as u32).to_be_bytes());
        }
        for step in 0..LAST_POSITION {
            let step_bytes = (step as u32).to_be_bytes();
            for lane in 0..4 {
                bufs[lane][N + 18..N + 22].copy_from_slice(&step_bytes);
                bufs[lane][N + 22..].copy_from_slice(&vals[lane]);
            }
            keccak::hash_many_short::<STEP_LEN, N>(&bufs, &mut out);
            vals = out;
        }
        ends[group..group + 4].copy_from_slice(&vals);
    }
    leaf_hash(param, leaf, &ends)
}

/// Verifies a signature against `formal/Scheme/Spec.lean`'s `verify` (with `u64` leaf index
/// so callers can also test out-of-range `e >= 2^32`).
#[cfg(test)]
pub fn verify_u64(key: &[u8], leaf: u64, message: &[u8], signature: &[u8]) -> bool {
    if leaf >= LEAVES {
        return false;
    }
    verify(key, leaf as LeafIndex, message, signature)
}

/// Verifies a signature (`pk: 40 B`, `e: u32`, `m: 40 B`, `sig: 2,260 B`).
pub fn verify(key: &[u8], leaf: LeafIndex, message: &[u8], signature: &[u8]) -> bool {
    let (Ok(key), Ok(message), Ok(sig_bytes)) = (
        <&Key>::try_from(key),
        <&Message>::try_from(message),
        <&[u8; SIGNATURE_SIZE]>::try_from(signature),
    ) else {
        return false;
    };
    let root = root_of(key);
    let param = param_of(key);
    let sig = Signature::from_bytes(sig_bytes);
    let d = message_digest(&sig.randomizer, &param, &root, leaf, message);
    let x = digits(&d);
    let sum: usize = x.iter().map(|&digit| usize::from(digit)).sum();
    if sum != TARGET_SUM {
        return false;
    }
    let ends = array::from_fn(|i| {
        chain(
            &param,
            leaf,
            i,
            usize::from(x[i]),
            LAST_POSITION,
            sig.values[i],
        )
    });
    let mut cur = leaf_hash(&param, leaf, &ends);
    for (level, sibling) in sig.path.iter().enumerate() {
        let children = if (leaf >> level) & 1 == 0 {
            [cur, *sibling]
        } else {
            [*sibling, cur]
        };
        let parent_index = (u64::from(leaf) >> (level + 1)) as u32;
        cur = node(&param, level + 1, parent_index, &children);
    }
    cur == root
}

/// Seed-derived helpers matching `formal/Scheme/Spec.lean` and `evm/xmss.py`.
pub mod from_seed {
    use std::ops::RangeInclusive;

    use super::{
        ADRS_KEYS, ADRS_SURROGATE, ADRS_WOTS_PRF, CHAINS, Digest, FRAME, LeafIndex, Message, N,
        PublicParam, Randomizer, Seed, SkPrf, TAG, adrs,
    };
    use crate::keccak;

    /// `(P, SK.prf)` bound to the inclusive leaf range `first..=last`:
    /// `SHAKE256(TAG || 0x00000000 || BE32(first) || BE32(last) || ADRS(KEYS) || S, 52)`.
    pub fn key_values(seed: &Seed, leaves: &RangeInclusive<LeafIndex>) -> (PublicParam, SkPrf) {
        let first = leaves.start().to_be_bytes();
        let last = leaves.end().to_be_bytes();
        let a = adrs(ADRS_KEYS, 0, 0, 0);
        let mut out = [0u8; N + 32];
        keccak::shake256(&[TAG, &[0, 0, 0, 0], &first, &last, &a, seed], &mut out);
        (out[..N].try_into().unwrap(), out[N..].try_into().unwrap())
    }

    /// Chain starts `SHAKE256(P || ADRS(WOTS_PRF, e, 0, 0) || S, 80 * 20)`.
    pub fn chain_starts(param: &PublicParam, seed: &Seed, leaf: LeafIndex) -> [Digest; CHAINS] {
        let a = adrs(ADRS_WOTS_PRF, leaf, 0, 0);
        let mut starts = [[0u8; N]; CHAINS];
        keccak::shake256(&[param, &a, seed], starts.as_flattened_mut());
        starts
    }

    /// Surrogate node for pruned-key construction outside the active range:
    /// `SHAKE256(P || ADRS(SURROGATE, 0, level, index) || S, 20)`.
    pub fn surrogate(param: &PublicParam, seed: &Seed, level: usize, index: u32) -> Digest {
        let a = adrs(ADRS_SURROGATE, 0, level as u32, index);
        let mut out = [0u8; N];
        keccak::shake256(&[param, &a, seed], &mut out);
        out
    }

    /// First randomizer `R0 = Keccak256(SK.prf || P || FRAME || M || BE32(e))[0..20]`.
    pub fn first_randomizer(
        sk_prf: &SkPrf,
        param: &PublicParam,
        leaf: LeafIndex,
        message: &Message,
    ) -> Randomizer {
        let leaf_be = leaf.to_be_bytes();
        keccak::keccak256_parts(&[sk_prf, param, &FRAME, message, &leaf_be])[..N]
            .try_into()
            .unwrap()
    }
}

/// Which 20-byte field inside the 124-byte digest input a search varies.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Searched {
    /// The randomizer (`0..20`).
    Randomizer,
    /// The second half of the 40-byte message (`100..120`).
    MessageEnd,
}

/// Batched Keccak-256 evaluator for `R || P || root || FRAME || M || BE32(e)` varying one
/// 20-byte field, using pre-packed 17-lane blocks and 4-way `keccak_f_x4`.
pub struct Trials {
    base: [u8; DIGEST_INPUT_LEN],
    base_words: [u64; RATE_LANES],
    searched: Searched,
}

impl Trials {
    pub fn new(
        param: &PublicParam,
        root: &Digest,
        leaf: LeafIndex,
        message: &Message,
        randomizer: &Randomizer,
        searched: Searched,
    ) -> Self {
        let base = inputs::digest_array(randomizer, param, root, leaf, message);
        let base_words = keccak::pack_single_block(&base);
        Self {
            base,
            base_words,
            searched,
        }
    }

    /// Evaluates the truncated 20-byte digest for each candidate in `values`.
    pub fn digests(&self, values: &[Digest], digests: &mut [Digest]) {
        assert_eq!(values.len(), digests.len());
        let mut i = 0usize;
        match self.searched {
            Searched::Randomizer => {
                // Bytes 0..20 occupy words 0, 1, and low 4 bytes of word 2.
                let w2_hi = self.base_words[2] & !0xffff_ffffu64;
                while i + 4 <= values.len() {
                    let mut state = [[0u64; 4]; 25];
                    for w in 3..RATE_LANES {
                        let v = self.base_words[w];
                        state[w] = [v, v, v, v];
                    }
                    for lane in 0..4 {
                        let val = &values[i + lane];
                        state[0][lane] = u64::from_le_bytes(val[0..8].try_into().unwrap());
                        state[1][lane] = u64::from_le_bytes(val[8..16].try_into().unwrap());
                        let tail = u32::from_le_bytes(val[16..20].try_into().unwrap()) as u64;
                        state[2][lane] = w2_hi | tail;
                    }
                    keccak::keccak_f_x4(&mut state);
                    for lane in 0..4 {
                        digests[i + lane][0..8].copy_from_slice(&state[0][lane].to_le_bytes());
                        digests[i + lane][8..16].copy_from_slice(&state[1][lane].to_le_bytes());
                        digests[i + lane][16..20]
                            .copy_from_slice(&state[2][lane].to_le_bytes()[..4]);
                    }
                    i += 4;
                }
            }
            Searched::MessageEnd => {
                // Bytes 100..120 occupy high 4 bytes of word 12, all of word 13, and all of word 14.
                let w12_lo = self.base_words[12] & 0xffff_ffffu64;
                while i + 4 <= values.len() {
                    let mut state = [[0u64; 4]; 25];
                    for w in 0..RATE_LANES {
                        if w != 12 && w != 13 && w != 14 {
                            let v = self.base_words[w];
                            state[w] = [v, v, v, v];
                        }
                    }
                    for lane in 0..4 {
                        let val = &values[i + lane];
                        let head = u32::from_le_bytes(val[0..4].try_into().unwrap()) as u64;
                        state[12][lane] = w12_lo | (head << 32);
                        state[13][lane] = u64::from_le_bytes(val[4..12].try_into().unwrap());
                        state[14][lane] = u64::from_le_bytes(val[12..20].try_into().unwrap());
                    }
                    keccak::keccak_f_x4(&mut state);
                    for lane in 0..4 {
                        digests[i + lane][0..8].copy_from_slice(&state[0][lane].to_le_bytes());
                        digests[i + lane][8..16].copy_from_slice(&state[1][lane].to_le_bytes());
                        digests[i + lane][16..20]
                            .copy_from_slice(&state[2][lane].to_le_bytes()[..4]);
                    }
                    i += 4;
                }
            }
        }

        // Handle leftover 0..3 items via scalar Keccak-256.
        let at = match self.searched {
            Searched::Randomizer => 0,
            Searched::MessageEnd => 100,
        };
        while i < values.len() {
            let mut input = self.base;
            input[at..at + N].copy_from_slice(&values[i]);
            digests[i] = th_of(&input);
            i += 1;
        }
    }
}

/// Global one-time-key opening guard across a generator run.
static OPENED: Mutex<BTreeMap<(Key, LeafIndex), Digest>> = Mutex::new(BTreeMap::new());

/// Records that the one-time key at `leaf` of `key` signed `digest`. Panics if the same
/// `(key, leaf)` opens a second distinct digest.
pub fn opened(key: &Key, leaf: LeafIndex, digest: &Digest) {
    let first = *OPENED
        .lock()
        .unwrap()
        .entry((*key, leaf))
        .or_insert(*digest);
    assert_eq!(
        first, *digest,
        "the one-time key at leaf {leaf:#010x} of a key signs two digests"
    );
}

/// Pruned secret key over an inclusive leaf range `first..=last` (test-only construction matching
/// `evm/xmss.py:keygen_range`). Caches every active Merkle tree level for fast signing across
/// the range.
pub struct SecretKey {
    seed: Seed,
    param: PublicParam,
    prf: SkPrf,
    root: Digest,
    public: Key,
    first: LeafIndex,
    last: LeafIndex,
    /// `levels[z]` holds nodes from `(first >> z)` through `(last >> z)` inclusive.
    levels: Vec<Vec<Digest>>,
}

impl SecretKey {
    /// Builds a pruned key over `leaves` sequentially on the calling thread (safe to call from
    /// inside an outer parallel pool without nesting pools).
    pub fn over(seed: &Seed, leaves: RangeInclusive<LeafIndex>) -> Self {
        Self::build(seed, leaves, false)
    }

    /// Builds a pruned key over `leaves`, parallelizing leaf hashing across cores.
    pub fn over_parallel(seed: &Seed, leaves: RangeInclusive<LeafIndex>) -> Self {
        Self::build(seed, leaves, true)
    }

    fn build(seed: &Seed, leaves: RangeInclusive<LeafIndex>, use_parallel: bool) -> Self {
        assert!(!leaves.is_empty(), "a range must have at least one leaf");
        let (first, last) = (*leaves.start(), *leaves.end());
        let (param, prf) = from_seed::key_values(seed, &leaves);

        let leaf_indices: Vec<LeafIndex> = (first..=last).collect();
        let level0: Vec<Digest> = if use_parallel && leaf_indices.len() >= 16 {
            parallel(&leaf_indices, |&e| wots_pk(&param, seed, e))
        } else {
            leaf_indices
                .iter()
                .map(|&e| wots_pk(&param, seed, e))
                .collect()
        };

        let mut levels = Vec::with_capacity(HEIGHT + 1);
        levels.push(level0);
        for z in 1..=HEIGHT {
            let low = levels.last().unwrap();
            let base = u64::from(first) >> (z - 1);
            let parent_first = u64::from(first) >> z;
            let parent_last = u64::from(last) >> z;
            let child = |j: u64| -> Digest {
                if j >= base && ((j - base) as usize) < low.len() {
                    low[(j - base) as usize]
                } else {
                    from_seed::surrogate(&param, seed, z - 1, j as u32)
                }
            };
            let high: Vec<Digest> = (parent_first..=parent_last)
                .map(|j| node(&param, z, j as u32, &[child(2 * j), child(2 * j + 1)]))
                .collect();
            levels.push(high);
        }

        let root = levels[HEIGHT][0];
        let public = key_of(&root, &param);
        Self {
            seed: *seed,
            param,
            prf,
            root,
            public,
            first,
            last,
            levels,
        }
    }

    pub fn public_key(&self) -> Key {
        self.public
    }

    /// Signs `message` at `leaf` within `attempts` randomizer tries (`ATTEMPTS = 2^32` for spec
    /// signing), returning `None` if exhausted.
    pub fn try_sign(&self, message: &Message, leaf: LeafIndex, attempts: u64) -> Option<Signature> {
        assert!(
            self.first <= leaf && leaf <= self.last,
            "leaf {leaf:#010x} outside key range {:#010x}..={:#010x}",
            self.first,
            self.last
        );
        let r0 = from_seed::first_randomizer(&self.prf, &self.param, leaf, message);
        let trials = Trials::new(
            &self.param,
            &self.root,
            leaf,
            message,
            &r0,
            Searched::Randomizer,
        );

        const BATCH: usize = 64;
        let mut vals = [[0u8; N]; BATCH];
        let mut digs = [[0u8; N]; BATCH];
        let mut found_counter = None;
        let mut start = 0u64;
        while start < attempts {
            let count = (attempts - start).min(BATCH as u64) as usize;
            for (j, val) in vals.iter_mut().enumerate().take(count) {
                *val = be160_add(&r0, start + j as u64);
            }
            trials.digests(&vals[..count], &mut digs[..count]);
            if let Some(hit) = digs[..count]
                .iter()
                .position(|d| crate::build::digit_sum(d) == TARGET_SUM)
            {
                found_counter = Some(start + hit as u64);
                break;
            }
            start += count as u64;
        }
        let counter = found_counter?;
        let randomizer = be160_add(&r0, counter);
        let digest = message_digest(&randomizer, &self.param, &self.root, leaf, message);
        let x = digits(&digest);
        let starts = from_seed::chain_starts(&self.param, &self.seed, leaf);
        let values =
            array::from_fn(|i| chain(&self.param, leaf, i, 0, usize::from(x[i]), starts[i]));
        let path = array::from_fn(|z| {
            let sib_idx = (u64::from(leaf) >> z) ^ 1;
            let base = u64::from(self.first) >> z;
            if sib_idx >= base && ((sib_idx - base) as usize) < self.levels[z].len() {
                self.levels[z][(sib_idx - base) as usize]
            } else {
                from_seed::surrogate(&self.param, &self.seed, z, sib_idx as u32)
            }
        });
        let sig = Signature {
            randomizer,
            values,
            path,
        };
        assert!(
            verify(&self.public, leaf, message, &sig.to_bytes()),
            "signer produced a signature that verify rejects"
        );
        opened(&self.public, leaf, &digest);
        Some(sig)
    }

    /// Signs `message` at `leaf` with the spec bound (`ATTEMPTS = 2^32`).
    pub fn sign(&self, message: &Message, leaf: LeafIndex) -> Signature {
        self.try_sign(message, leaf, ATTEMPTS)
            .expect("no codeword found within ATTEMPTS")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bytes::{hex, labeled, labeled_message, unhex_bare};

    fn seed_of(byte: u8) -> Seed {
        [byte; 32]
    }

    /// Pins four pruned public keys computed independently with `evm/xmss.py`.
    #[test]
    fn pruned_keys_match_pinned_baseline() {
        let leaves = [7..=7, 0..=2, 1020..=1030, u32::MAX - 2..=u32::MAX];
        let keys = [
            "0xa8a8164029a65b6b2a277dcb41826914e4153709e077f0fb6b50d82478e52eb65557077379d41c8b",
            "0xe67bfa1be001ebb8a853531842c2d0623f11c080759263eb242695d39f49223722d55669ecb8d0ee",
            "0xaa8c1740a128259bd31393dcbf6d160700cc29d356f6061df4b27a7e77175d22869e082d720fac32",
            "0xd922b715dfdab85b5cfc05de667411a3c557a71ed596bb428b64c308bc2646d43d3799927530d739",
        ];
        for (k, (leaves, key)) in leaves.into_iter().zip(keys).enumerate() {
            let secret = SecretKey::over(&seed_of(k as u8), leaves.clone());
            assert_eq!(hex(&secret.public_key()), key, "{leaves:?}");
            let par = SecretKey::over_parallel(&seed_of(k as u8), leaves.clone());
            assert_eq!(par.public_key(), secret.public_key(), "parallel {leaves:?}");
        }
    }

    /// Pins the `formal/Tests/Spec.lean` vectors (`lowPublicKey`, `highPublicKey`, `R0 + 7`,
    /// `keys`, `wotsPk0`, `wotsPk1`, `treeNode`, `sum159Signature`, `sum161Signature`,
    /// `rootBitSignature`).
    #[test]
    fn matches_formal_spec_tests() {
        let seed: Seed = array::from_fn(|i| (0x80 + i) as u8);
        let message: Message = array::from_fn(|i| (0x21 + i) as u8);

        // Full-range P and SK.prf, wotsPk0, wotsPk1, parent node.
        let (full_p, full_prf) = from_seed::key_values(&seed, &(0..=LeafIndex::MAX));
        assert_eq!(hex(&full_p), "0x059e25c0304ba30b49f4852322b20664943b6aee");
        assert_eq!(
            hex(&full_prf),
            "0xf65d140aed2cbab3b4ce7a1927063ab6605a059aabc0c502d4e948f0818976d8"
        );
        let starts0 = from_seed::chain_starts(&full_p, &seed, 0);
        assert_eq!(
            hex(&starts0[0]),
            "0xdef237ff62257756cbcda2d8f886af504bda3bf0"
        );
        assert_eq!(
            hex(&starts0[CHAINS - 1]),
            "0xcdd3b4fbe3fb2b47f3ce8d0252f18bd5ae73e1de"
        );
        let pk0 = wots_pk(&full_p, &seed, 0);
        let pk1 = wots_pk(&full_p, &seed, 1);
        assert_eq!(hex(&pk0), "0x186cbc5cc088befbe79bbeddca6b4aacfe976a07");
        assert_eq!(hex(&pk1), "0x8a949a8cf259114c0c1bb12270fe9c70a0b751b0");
        assert_eq!(
            hex(&node(&full_p, 1, 0, &[pk0, pk1])),
            "0xe47ab7bc43605302312db5a2cb5b8efdefc7c823"
        );

        // Low pruned key over 0..=1023 at leaf 612 (`R0 + 7`, attempt 8).
        let low = SecretKey::over_parallel(&seed, 0..=1023);
        assert_eq!(
            hex(&low.public_key()),
            "0x0e61665e8237e574498b7d1612dcaaa81ca3b79e249b3f5c33cb7304617e77b817102e1ce1ee1322"
        );
        let r0 = from_seed::first_randomizer(&low.prf, &low.param, 612, &message);
        assert_eq!(hex(&r0), "0x0b9d9652873f67565bcbcc02be136d80ae59a3b9");
        // Exhausting before attempt 8 returns None.
        assert!(low.try_sign(&message, 612, 7).is_none());
        let low_sig = low.try_sign(&message, 612, 8).unwrap();
        assert_eq!(low_sig.randomizer, be160_add(&r0, 7));
        assert_eq!(
            hex(&low_sig.randomizer),
            "0x0b9d9652873f67565bcbcc02be136d80ae59a3c0"
        );
        assert!(verify(
            &low.public_key(),
            612,
            &message,
            &low_sig.to_bytes()
        ));
        assert!(!verify_u64(
            &low.public_key(),
            1u64 << HEIGHT,
            &message,
            &low_sig.to_bytes()
        ));
        assert!(!verify_u64(
            &low.public_key(),
            (1u64 << HEIGHT) + 612,
            &message,
            &low_sig.to_bytes()
        ));

        // High pruned key over (2^32 - 3)..=(2^32 - 1) at leaf 2^32 - 1.
        let high = SecretKey::over(&seed, (u32::MAX - 2)..=u32::MAX);
        assert_eq!(
            hex(&high.public_key()),
            "0x51f2156e879d5ccadff172e9e3eada9d0b6e1d4d14bfbfbd68dd8b9c2a6a7742a8e607be430b8514"
        );
        let high_sig = high.sign(&message, u32::MAX);
        assert_eq!(
            hex(&high_sig.randomizer),
            "0x3ec7471fca52fc6329ece4ebba711388cc29a8aa"
        );
        assert!(verify(
            &high.public_key(),
            u32::MAX,
            &message,
            &high_sig.to_bytes()
        ));

        // sum159 (R = 19980), sum161 (R = 476937), and rootBit (R = 22404) from Tests/Spec.lean.
        let high_root = root_of(&high.public_key());
        let high_param = param_of(&high.public_key());
        let starts_max = from_seed::chain_starts(&high_param, &seed, u32::MAX);
        for (counter, expected_sum) in [(19_980u64, TARGET_SUM - 1), (476_937u64, TARGET_SUM + 1)] {
            let r = be160_add(&[0; N], counter);
            let d = message_digest(&r, &high_param, &high_root, u32::MAX, &message);
            let x = digits(&d);
            let sum: usize = x.iter().map(|&v| usize::from(v)).sum();
            assert_eq!(sum, expected_sum);
            let values = array::from_fn(|i| {
                chain(
                    &high_param,
                    u32::MAX,
                    i,
                    0,
                    usize::from(x[i]),
                    starts_max[i],
                )
            });
            let sig = Signature {
                randomizer: r,
                values,
                path: high_sig.path,
            };
            assert!(!verify(
                &high.public_key(),
                u32::MAX,
                &message,
                &sig.to_bytes()
            ));
            let ex =
                crate::explain::explain(&high.public_key(), u32::MAX, &message, &sig.to_bytes());
            assert_eq!(ex.fails, [crate::explain::Check::Codeword]);
            assert_eq!(ex.trace.unwrap().reached(), high_root);
        }

        let mut root_bit_pk = high.public_key();
        root_bit_pk[N - 1] ^= 1;
        assert_eq!(
            hex(&root_bit_pk),
            "0x51f2156e879d5ccadff172e9e3eada9d0b6e1d4c14bfbfbd68dd8b9c2a6a7742a8e607be430b8514"
        );
        let r_rootbit = be160_add(&[0; N], 22_404);
        let d_rb = message_digest(
            &r_rootbit,
            &high_param,
            &root_of(&root_bit_pk),
            u32::MAX,
            &message,
        );
        let x_rb = digits(&d_rb);
        assert_eq!(
            x_rb.iter().map(|&v| usize::from(v)).sum::<usize>(),
            TARGET_SUM
        );
        let values_rb = array::from_fn(|i| {
            chain(
                &high_param,
                u32::MAX,
                i,
                0,
                usize::from(x_rb[i]),
                starts_max[i],
            )
        });
        let sig_rb = Signature {
            randomizer: r_rootbit,
            values: values_rb,
            path: high_sig.path,
        };
        assert!(!verify(
            &root_bit_pk,
            u32::MAX,
            &message,
            &sig_rb.to_bytes()
        ));
        let ex_rb = crate::explain::explain(&root_bit_pk, u32::MAX, &message, &sig_rb.to_bytes());
        assert_eq!(ex_rb.fails, [crate::explain::Check::Root]);
        assert_eq!(ex_rb.trace.unwrap().reached(), high_root);
        // Reference first 40 bytes match Tests/Spec.lean.
        assert_eq!(
            sig_rb.to_bytes()[..40],
            unhex_bare(
                "0000000000000000000000000000000000005784e2f281ea016fb9d802d3be8b2315bdcebaeede86"
            )
            .unwrap()[..]
        );
    }

    /// Batched `wots_pk` matches scalar chain-by-chain `wots_pk`.
    #[test]
    fn batched_wots_pk_matches_scalar() {
        let seed = labeled("batched wots seed");
        for leaf in [0, 1, 7, 0xa5c3_7e19, u32::MAX] {
            let (param, _) = from_seed::key_values(&seed, &(leaf..=leaf));
            let starts = from_seed::chain_starts(&param, &seed, leaf);
            let scalar_ends =
                array::from_fn(|i| chain(&param, leaf, i, 0, LAST_POSITION, starts[i]));
            let scalar_leaf = leaf_hash(&param, leaf, &scalar_ends);
            assert_eq!(wots_pk(&param, &seed, leaf), scalar_leaf, "leaf {leaf}");
        }
    }

    /// Signature layout: 2,260 bytes, explicit leaf index.
    #[test]
    fn signature_layout() {
        let secret = SecretKey::over(&labeled("layout"), 0x0102_0304..=0x0102_0304);
        let message = labeled_message("layout message");
        let signature = secret.sign(&message, 0x0102_0304);
        let bytes = signature.to_bytes();
        assert_eq!(bytes.len(), 2260);
        assert_eq!(bytes[RANDOMIZER_AT..VALUES_AT], signature.randomizer);
        assert_eq!(bytes[VALUES_AT..VALUES_AT + N], signature.values[0]);
        assert_eq!(bytes[PATH_AT - N..PATH_AT], signature.values[CHAINS - 1]);
        assert_eq!(bytes[PATH_AT..PATH_AT + N], signature.path[0]);
        assert_eq!(bytes[SIGNATURE_SIZE - N..], signature.path[HEIGHT - 1]);
        assert_eq!(Signature::from_bytes(&bytes), signature);
        assert!(verify(&secret.public_key(), 0x0102_0304, &message, &bytes));
        assert!(!verify(&secret.public_key(), 0x0403_0201, &message, &bytes));
    }

    #[test]
    fn verify_rejects_wrong_lengths_and_high_leaf() {
        let secret = SecretKey::over(&labeled("lengths"), 5..=5);
        let (key, message) = (secret.public_key(), labeled_message("lengths message"));
        let signature = secret.sign(&message, 5).to_bytes();
        assert!(verify(&key, 5, &message, &signature));
        assert!(!verify(&key[..KEY_SIZE - 1], 5, &message, &signature));
        assert!(!verify(&[&key[..], &[0]].concat(), 5, &message, &signature));
        assert!(!verify(&key, 5, &message[..MESSAGE_SIZE - 1], &signature));
        assert!(!verify(&key, 5, &[&message[..], &[0]].concat(), &signature));
        assert!(!verify(&key, 5, &message, &signature[..SIGNATURE_SIZE - 1]));
        assert!(!verify(&key, 5, &message, &[&signature[..], &[0]].concat()));
        assert!(!verify(&key, 5, &message, &[]));
        assert!(!verify_u64(&key, LEAVES, &message, &signature));
        assert!(!verify_u64(&key, LEAVES + 5, &message, &signature));
    }

    #[test]
    #[should_panic(expected = "signs two digests")]
    fn a_one_time_key_signs_one_digest() {
        let secret = SecretKey::over(&labeled("one digest"), 9..=10);
        let message = labeled_message("one digest message");
        assert_eq!(secret.sign(&message, 9), secret.sign(&message, 9));
        secret.sign(&labeled_message("another message"), 10);
        secret.sign(&labeled_message("another message"), 9);
    }

    #[test]
    fn inputs_hash_to_scheme_values() {
        let drawn = |label: &str| -> Digest { labeled(label)[..N].try_into().unwrap() };
        let (param, root, leaf) = (
            drawn("inputs parameter"),
            drawn("inputs root"),
            0xa5c3_7e19u32,
        );
        let message = labeled_message("inputs message");
        let randomizer = drawn("inputs randomizer");

        let input = inputs::digest(&randomizer, &param, &root, leaf, &message);
        assert_eq!(
            th_of(&input),
            message_digest(&randomizer, &param, &root, leaf, &message)
        );
        assert_eq!(input.len(), 124);
        assert_eq!(input[..20], randomizer);
        assert_eq!(input[20..40], param);
        assert_eq!(input[40..60], root);
        assert_eq!(input[60..62], [0x00, 0x12]);
        assert_eq!(&input[62..80], b"leanXMSS:h32w4T160");
        assert_eq!(input[80..120], message);
        assert_eq!(input[120..124], [0xa5, 0xc3, 0x7e, 0x19]);

        let value = drawn("inputs value");
        for (i, from) in [(0, 0), (1, 1), (79, 2), (39, 0)] {
            let input = inputs::chain_step(&param, leaf, i, from, &value);
            assert_eq!(
                th_of(&input),
                chain(&param, leaf, i, from, from + 1, value),
                "chain {i} from {from}"
            );
            assert_eq!(input.len(), 62);
            assert_eq!(input[..20], param);
            assert_eq!(input[20..29], [0; 9]);
            assert_eq!(input[29], 0);
            assert_eq!(input[30..34], leaf.to_be_bytes());
            assert_eq!(input[34..38], (i as u32).to_be_bytes());
            assert_eq!(input[38..42], (from as u32).to_be_bytes());
            assert_eq!(input[42..62], value);
        }

        let ends: [Digest; CHAINS] = array::from_fn(|i| drawn(&format!("inputs end {i}")));
        let input = inputs::leaf(&param, leaf, &ends);
        assert_eq!(th_of(&input), leaf_hash(&param, leaf, &ends));
        assert_eq!(input.len(), 1642);
        assert_eq!(input[..20], param);
        assert_eq!(input[20..29], [0; 9]);
        assert_eq!(input[29], 1);
        assert_eq!(input[30..34], leaf.to_be_bytes());
        assert_eq!(input[34..42], [0; 8]);
        assert_eq!(input[42..62], ends[0]);
        assert_eq!(input[1642 - N..], ends[CHAINS - 1]);

        let children = [drawn("inputs left"), drawn("inputs right")];
        for level in [1, 16, 17, 31, 32] {
            let index = (u64::from(leaf) >> level) as u32;
            let input = inputs::node(&param, level, index, &children);
            assert_eq!(
                th_of(&input),
                node(&param, level, index, &children),
                "level {level}"
            );
            assert_eq!(input.len(), 82);
            assert_eq!(input[..20], param);
            assert_eq!(input[20..29], [0; 9]);
            assert_eq!(input[29], 2);
            assert_eq!(input[30..34], [0; 4]);
            assert_eq!(input[34..38], (level as u32).to_be_bytes());
            assert_eq!(input[38..42], index.to_be_bytes());
            assert_eq!(input[42..62], children[0]);
            assert_eq!(input[62..82], children[1]);
        }
    }

    #[test]
    fn low_param_matches_known_answer_seed() {
        let seed: Seed = array::from_fn(|i| (0x80 + i) as u8);
        let (param, prf) = from_seed::key_values(&seed, &(0..=1023));
        assert_eq!(hex(&param), "0x249b3f5c33cb7304617e77b817102e1ce1ee1322");
        assert_eq!(
            hex(&prf),
            "0xdea44d72c73a816bb5083bc19d6691181afdc11f53b8c887f837f8bd3bc70b37"
        );
    }

    #[test]
    fn trials_match_scalar_message_digest() {
        let param: PublicParam = labeled("trials parameter")[..N].try_into().unwrap();
        let root: Digest = labeled("trials root")[..N].try_into().unwrap();
        let message = labeled_message("trials message");
        let randomizer: Randomizer = labeled("trials randomizer")[..N].try_into().unwrap();
        let leaf = 0xa5c3_7e19;
        let values: Vec<Digest> = (0..73)
            .map(|i| labeled(&format!("trial {i}"))[..N].try_into().unwrap())
            .collect();
        let mut digests = vec![[0; N]; values.len()];

        for len in [0usize, 1, 2, 3, 4, 5, 7, 63, 64, 65, 73] {
            Trials::new(
                &param,
                &root,
                leaf,
                &message,
                &randomizer,
                Searched::Randomizer,
            )
            .digests(&values[..len], &mut digests[..len]);
            for (value, digest) in values[..len].iter().zip(&digests[..len]) {
                let expected = message_digest(value, &param, &root, leaf, &message);
                assert_eq!(*digest, expected, "randomizer len {len}");
            }

            Trials::new(
                &param,
                &root,
                leaf,
                &message,
                &randomizer,
                Searched::MessageEnd,
            )
            .digests(&values[..len], &mut digests[..len]);
            for (value, digest) in values[..len].iter().zip(&digests[..len]) {
                let mut tried = message;
                tried[N..].copy_from_slice(value);
                let expected = message_digest(&randomizer, &param, &root, leaf, &tried);
                assert_eq!(*digest, expected, "message len {len}");
            }
        }
    }
}
