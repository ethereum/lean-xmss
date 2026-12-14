//! The `valid` suite: 233 signatures that verify.

use std::array;
use std::collections::{BTreeMap, BTreeSet};
use std::thread;

use crate::build::{self, OneTimeKey, Pattern};
use crate::bytes::{labeled, labeled_message};
use crate::case::{Case, Kind, Meant, Vectors};
use crate::scheme::{
    self, CHAINS, Digest, HEIGHT, LAST_POSITION, LeafIndex, MESSAGE_SIZE, Message, N, Randomizer,
    SecretKey,
};
use crate::suites::{Base, Signed};
use crate::threads::parallel;

pub const SUITE: &str = "valid";

/// The three base leaves modified by the rejection suites.
pub const BASE_LEAVES: [LeafIndex; 3] = [0, 0xffff_ffff, 0xa5c3_7e19];

const NAMED: [LeafIndex; 16] = [
    0,
    0xffff_ffff,
    0xa5c3_7e19,
    0x5555_5555,
    0xaaaa_aaaa,
    0x5a5a_5a5a,
    0xa5a5_a5a5,
    0x00ff_00ff,
    0xff00_ff00,
    0x0102_0304,
    0x1234_5678,
    0xdead_beef,
    0x0000_0180,
    0x0001_8000,
    0x0180_0000,
    0x8000_0001,
];

const DRAWN: usize = 32;
const RANGE_LAST: LeafIndex = 0xffff;
const RANGE: usize = 16;
const TOP_SPLIT: [LeafIndex; 2] = [0x7fff_ffff, 0x8000_0000];

pub fn leaf_name(leaf: LeafIndex) -> String {
    format!("leaf_{leaf:08x}")
}

pub struct Valid {
    cases: BTreeMap<String, Base>,
    one_time: BTreeMap<String, OneTimeKey>,
}

impl Valid {
    pub fn get(&self, name: &str) -> &Base {
        self.cases
            .get(name)
            .unwrap_or_else(|| panic!("no valid case {name}"))
    }

    pub fn bases(&self) -> [&Base; 3] {
        BASE_LEAVES.map(|leaf| self.get(&leaf_name(leaf)))
    }

    pub fn one_time(&self, name: &str) -> &OneTimeKey {
        &self.one_time[name]
    }
}

/// Tracks coverage of all 320 `(chain, digit)` arms (`80 * 4`).
#[derive(Clone, PartialEq, Eq)]
pub struct Arms([[bool; LAST_POSITION + 1]; CHAINS]);

impl Default for Arms {
    fn default() -> Self {
        Self([[false; LAST_POSITION + 1]; CHAINS])
    }
}

impl Arms {
    pub fn take(&mut self, digits: &[u8; CHAINS]) -> usize {
        let mut new = 0;
        for (taken, &digit) in self.0.iter_mut().zip(digits) {
            new += usize::from(!taken[usize::from(digit)]);
            taken[usize::from(digit)] = true;
        }
        new
    }

    pub fn all(&self) -> bool {
        self.0.iter().all(|chain| chain.iter().all(|&taken| taken))
    }
}

fn pruned(name: &str, leaf: LeafIndex) -> Signed {
    let secret = SecretKey::over(&labeled(&format!("valid {name} key")), leaf..=leaf);
    let message = labeled_message(&format!("valid {name} message"));
    Signed {
        key: secret.public_key(),
        leaf,
        message,
        signature: secret.sign(&message, leaf),
    }
}

struct Draft {
    one_time: OneTimeKey,
    message: Message,
    randomizer: Randomizer,
    path: [Digest; HEIGHT],
}

impl Draft {
    fn drawn(name: &str, leaf: LeafIndex) -> Self {
        let label = format!("valid {name}");
        let param = build::drawn(&format!("{label} parameter"));
        Self {
            one_time: OneTimeKey::drawn(&label, &param, leaf),
            message: labeled_message(&format!("{label} message")),
            randomizer: build::drawn(&format!("{label} randomizer")),
            path: build::drawn_path(&label),
        }
    }

    fn search_randomizer(self) -> Signed {
        self.search_randomizer_with(Pattern::CODEWORD)
    }

    fn search_randomizer_with(self, pattern: Pattern) -> Signed {
        let root = self.one_time.root(&self.path);
        let randomizer = build::search_randomizer(
            &self.one_time.param,
            &root,
            self.one_time.leaf,
            &self.message,
            &self.randomizer,
            pattern,
        );
        let signature = self
            .one_time
            .sign_for(&root, &self.message, &randomizer, &self.path);
        Signed {
            key: scheme::key_of(&root, &self.one_time.param),
            leaf: self.one_time.leaf,
            message: self.message,
            signature,
        }
    }

    fn search_message(self) -> Signed {
        self.search_message_with(Pattern::CODEWORD)
    }

    fn search_message_with(self, pattern: Pattern) -> Signed {
        let root = self.one_time.root(&self.path);
        let message = build::search_message(
            &self.one_time.param,
            &root,
            self.one_time.leaf,
            &self.message,
            &self.randomizer,
            pattern,
        );
        let signature = self
            .one_time
            .sign_for(&root, &message, &self.randomizer, &self.path);
        Signed {
            key: scheme::key_of(&root, &self.one_time.param),
            leaf: self.one_time.leaf,
            message,
            signature,
        }
    }
}

fn pruned_leaves() -> Vec<(&'static str, String, LeafIndex)> {
    let mut leaves: Vec<(&'static str, String, LeafIndex)> = Vec::new();
    let bits = 0..HEIGHT as u32;
    leaves.extend(bits.clone().map(|k| ("bit", format!("bit_{k:02}"), 1 << k)));
    leaves.extend(
        bits.clone()
            .map(|k| ("all_but_bit", format!("all_but_bit_{k:02}"), !(1 << k))),
    );
    let runs = 2..HEIGHT as u32 - 1;
    leaves.extend(
        runs.clone()
            .map(|k| ("low_ones", format!("low_ones_{k:02}"), (1 << k) - 1)),
    );
    leaves.extend(runs.map(|k| ("high_ones", format!("high_ones_{k:02}"), !((1 << k) - 1))));
    leaves.extend(NAMED.map(|leaf| ("named", leaf_name(leaf), leaf)));

    let mut taken: BTreeSet<LeafIndex> = leaves.iter().map(|(_, _, leaf)| *leaf).collect();
    assert_eq!(taken.len(), leaves.len(), "a leaf in two families");
    for i in 0..DRAWN {
        let leaf = (0..)
            .map(|attempt| labeled(&format!("valid drawn leaf {i} attempt {attempt}")))
            .map(|bytes| LeafIndex::from_le_bytes(bytes[..4].try_into().unwrap()))
            .find(|leaf| !taken.contains(leaf))
            .unwrap();
        taken.insert(leaf);
        leaves.push(("drawn", format!("drawn_{i:02}"), leaf));
    }
    leaves
}

fn range_leaves() -> Vec<LeafIndex> {
    let mut leaves = BTreeSet::from([0, 1, RANGE_LAST]);
    let mut attempt = 0;
    while leaves.len() < RANGE {
        let bytes = labeled(&format!("valid range leaf attempt {attempt}"));
        leaves.insert(LeafIndex::from_le_bytes(bytes[..4].try_into().unwrap()) & RANGE_LAST);
        attempt += 1;
    }
    leaves.into_iter().collect()
}

pub fn add(vectors: &mut Vectors) -> Valid {
    let mut valid = Valid {
        cases: BTreeMap::new(),
        one_time: BTreeMap::new(),
    };
    fn add(
        vectors: &mut Vectors,
        valid: &mut Valid,
        family: &str,
        name: &str,
        kind: Kind,
        signed: Signed,
    ) {
        let case = Case::new(SUITE, family, name, kind, Meant::Verifies, signed.input());
        vectors.add(case.clone());
        assert!(
            valid
                .cases
                .insert(name.to_string(), Base::of(case))
                .is_none()
        );
    }

    // Build the 65,536-leaf range key on a dedicated background thread (no nested pool) while
    // the 170 single-leaf keys and arms_leaf0 run across the remaining cores.
    let range_key = thread::spawn(|| SecretKey::over(&labeled("valid range key"), 0..=RANGE_LAST));

    let leaves = pruned_leaves();
    let signed = parallel(&leaves, |(_, name, leaf)| pruned(name, *leaf));
    for ((family, name, _), signed) in leaves.iter().zip(signed) {
        add(vectors, &mut valid, family, name, Kind::Pruned, signed);
    }

    let mut taken = Arms::default();
    taken.take(&valid.get(&leaf_name(0)).signed.trace().digits);
    let (mut kept, mut candidate) = (0, 0);
    while !taken.all() {
        let candidates: Vec<usize> = (candidate..candidate + 16).collect();
        candidate += candidates.len();
        let signed = parallel(&candidates, |candidate| {
            pruned(&format!("arms_leaf0 candidate {candidate}"), 0)
        });
        for signed in signed {
            if taken.take(&signed.trace().digits) > 0 {
                let name = format!("arms_leaf0_{kept:02}");
                add(
                    vectors,
                    &mut valid,
                    "arms_leaf0",
                    &name,
                    Kind::Pruned,
                    signed,
                );
                kept += 1;
            }
        }
    }

    let secret = range_key.join().unwrap();
    let leaves: Vec<(usize, LeafIndex)> = range_leaves().into_iter().enumerate().collect();
    let signed = parallel(&leaves, |(i, leaf)| {
        let message = labeled_message(&format!("valid range_{i:02} message"));
        Signed {
            key: secret.public_key(),
            leaf: *leaf,
            message,
            signature: secret.sign(&message, *leaf),
        }
    });
    for ((i, _), signed) in leaves.iter().zip(signed) {
        let name = format!("range_{i:02}");
        add(vectors, &mut valid, "range", &name, Kind::Range, signed);
    }

    let secret = SecretKey::over(&labeled("valid top_split key"), TOP_SPLIT[0]..=TOP_SPLIT[1]);
    for (i, leaf) in TOP_SPLIT.into_iter().enumerate() {
        let name = format!("top_split_{i}");
        let message = labeled_message(&format!("valid {name} message"));
        let signed = Signed {
            key: secret.public_key(),
            leaf,
            message,
            signature: secret.sign(&message, leaf),
        };
        add(vectors, &mut valid, "top_split", &name, Kind::Range, signed);
    }

    let (zeros, ones): (Digest, Digest) = ([0x00; N], [0xff; N]);
    let (first, last, mixed) = (BASE_LEAVES[0], BASE_LEAVES[1], BASE_LEAVES[2]);
    let end_chains_zero = Pattern::CODEWORD.with_digit(0, 0).with_digit(CHAINS - 1, 0);
    let unusual: Vec<(&str, Signed)> = vec![
        ("randomizer_zeros", {
            let mut draft = Draft::drawn("randomizer_zeros", first);
            draft.randomizer = zeros;
            draft.search_message()
        }),
        ("randomizer_ones", {
            let mut draft = Draft::drawn("randomizer_ones", last);
            draft.randomizer = ones;
            draft.search_message()
        }),
        ("message_zeros", {
            let mut draft = Draft::drawn("message_zeros", first);
            draft.message = [0x00; MESSAGE_SIZE];
            draft.search_randomizer()
        }),
        ("message_ones", {
            let mut draft = Draft::drawn("message_ones", last);
            draft.message = [0xff; MESSAGE_SIZE];
            draft.search_randomizer()
        }),
        ("chain_values_zeros", {
            let mut draft = Draft::drawn("chain_values_zeros", first);
            draft.one_time.starts = [zeros; CHAINS];
            draft.search_randomizer_with(end_chains_zero)
        }),
        ("siblings_zeros", {
            let mut draft = Draft::drawn("siblings_zeros", first);
            draft.path = [zeros; HEIGHT];
            draft.search_randomizer()
        }),
        ("last_sibling_zeros", {
            let mut draft = Draft::drawn("last_sibling_zeros", first);
            draft.path[HEIGHT - 1] = zeros;
            draft.search_randomizer()
        }),
        ("siblings_equal_to_nodes", {
            let mut draft = Draft::drawn("siblings_equal_to_nodes", mixed);
            let (param, leaf) = (draft.one_time.param, draft.one_time.leaf);
            let mut node = draft.one_time.leaf_hash();
            draft.path = array::from_fn(|level| {
                let sibling = node;
                let index = (u64::from(leaf) >> (level + 1)) as u32;
                node = scheme::node(&param, level + 1, index, &[sibling, sibling]);
                sibling
            });
            draft.search_randomizer()
        }),
        ("parameter_zeros", {
            let mut draft = Draft::drawn("parameter_zeros", first);
            draft.one_time.param = zeros;
            draft.search_randomizer()
        }),
        ("parameter_ones", {
            let mut draft = Draft::drawn("parameter_ones", last);
            draft.one_time.param = ones;
            draft.search_randomizer()
        }),
        ("all_ones", {
            let mut draft = Draft::drawn("all_ones", last);
            draft.one_time.param = ones;
            draft.one_time.starts = [ones; CHAINS];
            draft.randomizer = ones;
            draft.path = [ones; HEIGHT];
            draft.search_message_with(end_chains_zero)
        }),
    ];
    for (name, signed) in unusual {
        add(
            vectors,
            &mut valid,
            "unusual_bytes",
            name,
            Kind::Built,
            signed,
        );
    }

    for (name, zero, other) in [
        ("root_first_byte_zero", 0, N - 1),
        ("root_last_byte_zero", N - 1, 0),
    ] {
        let mut draft = Draft::drawn(name, first);
        let (_, nodes) = draft.one_time.path_trace(&draft.path);
        let below = nodes[HEIGHT - 2];
        let param = draft.one_time.param;
        let last_sibling = (0..)
            .map(|attempt| build::drawn(&format!("valid {name} last sibling {attempt}")))
            .find(|sibling| {
                let root = scheme::node(&param, HEIGHT, 0, &[below, *sibling]);
                root[zero] == 0 && root[other] != 0
            })
            .unwrap();
        draft.path[HEIGHT - 1] = last_sibling;
        let signed = draft.search_randomizer();
        assert!(signed.key[zero] == 0 && signed.key[other] != 0);
        add(
            vectors,
            &mut valid,
            "zero_in_root",
            name,
            Kind::Built,
            signed,
        );
    }

    let name = "digest_byte_40";
    let signed =
        Draft::drawn(name, first).search_randomizer_with(Pattern::CODEWORD.with_byte(0x40));
    assert!(signed.trace().digest.contains(&0x40));
    add(
        vectors,
        &mut valid,
        "digest_byte",
        name,
        Kind::Built,
        signed,
    );

    for leaf in BASE_LEAVES {
        let name = format!("from_starts_{}", leaf_name(leaf));
        let label = format!("valid {name}");
        let param = build::drawn(&format!("{label} parameter"));
        let one_time = OneTimeKey::drawn(&label, &param, leaf);
        let path = build::drawn_path(&label);
        let root = one_time.root(&path);
        let message = labeled_message(&format!("{label} message"));
        let first = build::drawn(&format!("{label} randomizer"));
        let randomizer =
            build::search_randomizer(&param, &root, leaf, &message, &first, Pattern::CODEWORD);
        let signed = Signed {
            key: scheme::key_of(&root, &param),
            leaf,
            message,
            signature: one_time.sign_for(&root, &message, &randomizer, &path),
        };
        add(
            vectors,
            &mut valid,
            "from_starts",
            &name,
            Kind::Built,
            signed,
        );
        valid.one_time.insert(name, one_time);
    }

    for leaf in BASE_LEAVES {
        let name = format!("siblings_filled_again_{}", leaf_name(leaf));
        let signed = Draft::drawn(&name, leaf).search_randomizer();
        add(vectors, &mut valid, "refilled", &name, Kind::Built, signed);
    }

    let mut elsewhere = Arms::default();
    for base in valid.cases.values().filter(|base| base.signed.leaf != 0) {
        elsewhere.take(&base.signed.trace().digits);
    }
    assert!(
        elsewhere.all(),
        "an arm isn't taken at the leaves other than 0"
    );
    valid
}
