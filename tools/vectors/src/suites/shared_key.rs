//! The `shared_key` suite: 9 cases under the pruned known-answer key (`seed[i] = 0x80 + i`,
//! range `0..=1023`), signing the adjacent sibling leaf `613` (`0x00000265`, counter `179,963`)
//! and transplanting parts with `verify_valid` (`612` = `0x00000264`).

use crate::build::{self, OneTimeKey, Pattern};
use crate::bytes::labeled_message;
use crate::case::{Case, Kind, Meant, Vectors};
use crate::scheme::{self, LeafIndex, Message, Randomizer, from_seed};
use crate::suites::known_answer;
use crate::suites::transplant::two_signatures;
use crate::suites::{Base, Signed};

pub const SUITE: &str = "shared_key";

/// Adjacent sibling leaf sharing a parent with `known_answer::LEAF` (`612` = `0x00000264`).
pub const LEAF: LeafIndex = 613;

/// Pinned randomizer counter (`R = R0 + 179_963`) for `leaf_00000265`.
pub const NEIGHBOUR_COUNTER: u64 = 179_963;

fn one_time_signature(
    known: &Signed,
    leaf: LeafIndex,
    message: &Message,
) -> (OneTimeKey, Randomizer, Randomizer) {
    let seed = known_answer::seed();
    let (param, sk_prf) = from_seed::key_values(&seed, &known_answer::RANGE);
    assert_eq!(param, known.param());
    let root = known.root();
    let one_time = OneTimeKey {
        param,
        leaf,
        starts: from_seed::chain_starts(&param, &seed, leaf),
    };
    let first = from_seed::first_randomizer(&sk_prf, &param, leaf, message);
    let randomizer =
        build::search_randomizer(&param, &root, leaf, message, &first, Pattern::CODEWORD);
    (one_time, first, randomizer)
}

pub fn add(vectors: &mut Vectors, known: &Base) {
    let signed = &known.signed;
    assert_eq!(signed.leaf ^ 1, LEAF);

    // Adjacent sibling leaf `613` (`0x00000265`): its WOTS leaf hash must equal `verify_valid`'s
    // `path[0]`, and its `path[0]` is `verify_valid`'s WOTS leaf hash.
    let message = labeled_message("shared_key leaf_00000265 message");
    let (one_time, first, randomizer) = one_time_signature(signed, LEAF, &message);
    assert_eq!(
        randomizer,
        scheme::be160_add(&first, NEIGHBOUR_COUNTER),
        "shared_key neighbour counter mismatch"
    );
    assert_eq!(
        one_time.leaf_hash(),
        signed.signature.path[0],
        "the one-time key at {LEAF:#010x} does not match verify_valid path[0]"
    );
    let mut path = signed.signature.path;
    path[0] = signed.trace().leaf;
    assert_eq!(one_time.key(&path), signed.key);
    let neighbour = Signed {
        key: signed.key,
        leaf: LEAF,
        message,
        signature: one_time.sign_for(&signed.root(), &message, &randomizer, &path),
    };
    let name = format!("leaf_{LEAF:08x}");
    let case = Case::new(
        SUITE,
        "next_leaf",
        &name,
        Kind::Range,
        Meant::Verifies,
        neighbour.input(),
    );
    vectors.add(case.clone());

    for case in two_signatures(SUITE, known, &Base::of(case)) {
        vectors.add(case);
    }
}
