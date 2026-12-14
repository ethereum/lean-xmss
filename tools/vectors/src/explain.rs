//! Diagnostic step-by-step verification: digest, digits, chain ends, leaf, Merkle nodes,
//! and independent failure classification (`Size`, `Codeword`, `Root`).
//!
//! Unlike `scheme::verify` (which short-circuits on off-sum digests), `walk` deliberately
//! continues past off-sum digests so `Root` is classified independently. On `Size` errors it
//! stops immediately and never invents a `Root` diagnostic.

use std::array;

use crate::scheme::{
    self, CHAINS, Digest, HEIGHT, KEY_SIZE, Key, LAST_POSITION, LeafIndex, MESSAGE_SIZE, Message,
    N, SIGNATURE_SIZE, Signature, TARGET_SUM,
};

/// A check of a verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Check {
    /// The key and message are 40 bytes, and the signature is 2,260 bytes.
    Size,
    /// The digits of the digest sum to `T` (160).
    Codeword,
    /// The path reaches the root of the key.
    Root,
}

impl Check {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Size => "size",
            Self::Codeword => "codeword",
            Self::Root => "root",
        }
    }
}

/// What a verification computes on the way to the root.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Trace {
    pub digest: Digest,
    /// The 80 digits of the digest.
    pub digits: [u8; CHAINS],
    /// Their sum, which is `T` for a codeword.
    pub sum: usize,
    /// The end of each chain, from the value of the signature at the position of its digit.
    pub ends: [Digest; CHAINS],
    /// The leaf of the one-time key, which hashes the ends.
    pub leaf: Digest,
    /// The node of the path at each level from 1 to 32. The last one is the root.
    pub nodes: [Digest; HEIGHT],
}

impl Trace {
    pub fn reached(&self) -> Digest {
        self.nodes[HEIGHT - 1]
    }

    pub fn codeword(&self) -> bool {
        self.sum == TARGET_SUM
    }
}

/// Runs all verification hashes under `key` at explicit `leaf`, continuing past off-sum digests.
pub fn walk(key: &Key, leaf: LeafIndex, message: &Message, signature: &Signature) -> Trace {
    let root = scheme::root_of(key);
    let param = scheme::param_of(key);
    let digest = scheme::message_digest(&signature.randomizer, &param, &root, leaf, message);
    let digits = scheme::digits(&digest);
    let ends = array::from_fn(|i| {
        let from = usize::from(digits[i]);
        scheme::chain(&param, leaf, i, from, LAST_POSITION, signature.values[i])
    });
    let leaf_node = scheme::leaf_hash(&param, leaf, &ends);

    let mut nodes = [[0; N]; HEIGHT];
    let mut node = leaf_node;
    for (level, sibling) in signature.path.iter().enumerate() {
        let children = match (leaf >> level) & 1 {
            0 => [node, *sibling],
            _ => [*sibling, node],
        };
        let index = (u64::from(leaf) >> (level + 1)) as u32;
        node = scheme::node(&param, level + 1, index, &children);
        nodes[level] = node;
    }

    Trace {
        digest,
        digits,
        sum: digits.iter().map(|&digit| usize::from(digit)).sum(),
        ends,
        leaf: leaf_node,
        nodes,
    }
}

/// What a diagnostic verification finds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Explained {
    /// The steps, when every field has its exact size.
    pub trace: Option<Trace>,
    /// The checks that fail, in the order of `Check`. `Size` is always alone.
    pub fails: Vec<Check>,
}

impl Explained {
    pub fn output(&self) -> bool {
        self.fails.is_empty()
    }
}

pub fn explain(key: &[u8], leaf: LeafIndex, message: &[u8], signature: &[u8]) -> Explained {
    let (Ok(key), Ok(message), Ok(signature)) = (
        <&Key>::try_from(key),
        <&Message>::try_from(message),
        <&[u8; SIGNATURE_SIZE]>::try_from(signature),
    ) else {
        return Explained {
            trace: None,
            fails: vec![Check::Size],
        };
    };

    let trace = walk(key, leaf, message, &Signature::from_bytes(signature));
    let mut fails = Vec::new();
    if !trace.codeword() {
        fails.push(Check::Codeword);
    }
    if trace.reached() != scheme::root_of(key) {
        fails.push(Check::Root);
    }
    Explained {
        trace: Some(trace),
        fails,
    }
}

const _: () = assert!(KEY_SIZE == 40 && MESSAGE_SIZE == 40 && SIGNATURE_SIZE == 2260);

/// Checks that `explain` and `scheme::verify` agree on every test input.
#[cfg(test)]
pub fn agrees(key: &[u8], leaf: LeafIndex, message: &[u8], signature: &[u8]) -> Explained {
    let explained = explain(key, leaf, message, signature);
    assert_eq!(
        explained.output(),
        scheme::verify(key, leaf, message, signature),
        "explain and scheme::verify disagree"
    );
    explained
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::build::{self, OneTimeKey, Pattern};
    use crate::bytes::{labeled, labeled_message};
    use crate::scheme::{PATH_AT, RANDOMIZER_AT, SecretKey, VALUES_AT};

    fn signed() -> Vec<(Key, LeafIndex, Message, [u8; SIGNATURE_SIZE])> {
        [0, 0xffff_ffff, 0xa5c3_7e19, 0x0000_0100]
            .into_iter()
            .map(|leaf| {
                let secret = SecretKey::over(&labeled(&format!("explain {leaf}")), leaf..=leaf);
                let message = labeled_message(&format!("explain message {leaf}"));
                let signature = secret.sign(&message, leaf).to_bytes();
                (secret.public_key(), leaf, message, signature)
            })
            .collect()
    }

    #[test]
    fn signed_signatures_pass_every_check() {
        for (key, leaf, message, signature) in signed() {
            let explained = agrees(&key, leaf, &message, &signature);
            assert_eq!(explained.fails, []);
            assert!(explained.output());
            let trace = explained.trace.unwrap();
            assert_eq!(trace.sum, TARGET_SUM);
            assert_eq!(trace.reached(), scheme::root_of(&key));
        }
    }

    #[test]
    fn a_changed_bit_fails_the_check_of_its_part() {
        let both = vec![Check::Codeword, Check::Root];
        let root = vec![Check::Root];
        for (key, leaf, message, signature) in signed() {
            assert_eq!(agrees(&key, leaf ^ 1, &message, &signature).fails, both);
            assert_eq!(
                agrees(&key, leaf ^ (1 << 31), &message, &signature).fails,
                both
            );
            for at in [RANDOMIZER_AT, VALUES_AT - 1] {
                let mut changed = signature;
                changed[at] ^= 0x80;
                assert_eq!(
                    agrees(&key, leaf, &message, &changed).fails,
                    both,
                    "byte {at}"
                );
            }
            for at in [VALUES_AT, PATH_AT - 1, PATH_AT, SIGNATURE_SIZE - 1] {
                let mut changed = signature;
                changed[at] ^= 0x01;
                assert_eq!(
                    agrees(&key, leaf, &message, &changed).fails,
                    root,
                    "byte {at}"
                );
            }
            for at in [0, MESSAGE_SIZE - 1] {
                let mut changed = message;
                changed[at] ^= 0x01;
                assert_eq!(
                    agrees(&key, leaf, &changed, &signature).fails,
                    both,
                    "message {at}"
                );
            }
            for at in [0, N - 1, N, KEY_SIZE - 1] {
                let mut changed = key;
                changed[at] ^= 0x01;
                assert_eq!(
                    agrees(&changed, leaf, &message, &signature).fails,
                    both,
                    "key {at}"
                );
            }
        }

        // Wrong-root codeword passes codeword and fails root alone.
        let (param, leaf) = (build::drawn("explain wrong root param"), 5);
        let one_time = OneTimeKey::drawn("explain wrong root", &param, leaf);
        let path = build::drawn_path("explain wrong root");
        let mut wrong_root = one_time.root(&path);
        wrong_root[0] ^= 1;
        let key = scheme::key_of(&wrong_root, &param);
        let message = labeled_message("explain wrong root message");
        let randomizer = build::search_randomizer(
            &param,
            &wrong_root,
            leaf,
            &message,
            &build::drawn("explain wrong root r"),
            Pattern::CODEWORD,
        );
        let sig = one_time
            .sign_for(&wrong_root, &message, &randomizer, &path)
            .to_bytes();
        assert_eq!(agrees(&key, leaf, &message, &sig).fails, root);
    }

    #[test]
    fn another_size_fails_the_size_alone() {
        let (key, leaf, message, signature) = signed().remove(2);
        let size = vec![Check::Size];
        let longer = [&signature[..], &[0]].concat();
        for (key, message, signature) in [
            (&key[..KEY_SIZE - 1], &message[..], &signature[..]),
            (&key[..], &message[..MESSAGE_SIZE - 1], &signature[..]),
            (&key[..], &message[..], &signature[..SIGNATURE_SIZE - 1]),
            (&key[..], &message[..], &longer[..]),
            (&key[..], &message[..], &signature[..4]),
            (&key[..], &message[..], &[][..]),
        ] {
            let explained = agrees(key, leaf, message, signature);
            assert_eq!(explained.fails, size);
            assert!(!explained.output());
            assert_eq!(explained.trace, None);
        }
    }

    #[test]
    fn the_nodes_are_the_ones_of_the_tree() {
        let secret = SecretKey::over(&labeled("explain tree"), 8..=15);
        let key = secret.public_key();
        let signed: Vec<_> = (8..=15)
            .map(|leaf| {
                let message = labeled_message(&format!("explain tree message {leaf}"));
                let signature = secret.sign(&message, leaf);
                let trace = walk(&key, leaf, &message, &signature);
                assert_eq!(trace.reached(), scheme::root_of(&key));
                (leaf, signature, trace)
            })
            .collect();
        for (leaf, signature, _) in &signed {
            for (level, sib) in signature.path.iter().enumerate().take(3) {
                let other = leaf ^ (1 << level);
                let (_, _, trace) = &signed[(other - 8) as usize];
                let expected = match level {
                    0 => trace.leaf,
                    level => trace.nodes[level - 1],
                };
                assert_eq!(*sib, expected, "leaf {leaf} level {level}");
            }
        }
    }

    #[test]
    fn no_node_on_the_way_is_the_root() {
        let (key, leaf, message, signature) = signed().remove(2);
        let signature = Signature::from_bytes(&signature);
        let trace = walk(&key, leaf, &message, &signature);
        assert_eq!(trace.reached(), scheme::root_of(&key));
        let on_the_way = [&[trace.leaf][..], &trace.nodes[..HEIGHT - 1]].concat();
        assert!(on_the_way.iter().all(|node| *node != trace.reached()));
    }
}
