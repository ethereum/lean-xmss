//! The `known_answer` suite: curated known-answer witness (`seed[i] = 0x80 + i`, range `0..=1023`,
//! `leaf = 612`, `message[i] = 0x21 + i`) matching `formal/Tests/Spec.lean`, and its 11 rejects.
//!
//! Reads the curated golden inputs from `tools/vectors/fixtures/known_answer/` (outside the
//! generator-owned `vectors/` tree), independently verifies signing and the witness against the
//! pinned root and path, and emits all 12 cases under `verify/known_answer/<case>/data.yaml`.

use std::array;
use std::fs;
use std::ops::RangeInclusive;
use std::path::Path;

use crate::build::{self, OneTimeKey, Pattern};
use crate::bytes::unhex_bare;
use crate::case::{Case, Input, Kind, Meant, Vectors, parse_canonical_u32};
use crate::explain::Check::{self, Codeword, Root};
use crate::scheme::{
    self, KEY_SIZE, LeafIndex, MESSAGE_SIZE, N, SIGNATURE_SIZE, Seed, Signature, TARGET_SUM,
    from_seed,
};
use crate::suites::Base;

pub const SUITE: &str = "known_answer";

/// Leaf range of the pinned known-answer pruned key (`formal/Tests/Spec.lean`).
pub const RANGE: RangeInclusive<LeafIndex> = 0..=1023;

/// Leaf index of the pinned known-answer signature (`0x00000264`).
pub const LEAF: LeafIndex = 612;

/// Pinned randomizer counter (`R = R0 + 7`) for `verify_valid`.
pub const VALID_COUNTER: u64 = 7;

/// Pinned randomizer counters from `0` for the two `digit_sum` re-openings.
const DIGIT_SUM_159_COUNTER: u64 = 62_805;
const DIGIT_SUM_161_COUNTER: u64 = 66_473;

/// Public seed of the known-answer key: `S[i] = (0x80 + i) mod 256`.
pub fn seed() -> Seed {
    array::from_fn(|i| (0x80 + i) as u8)
}

/// Message of `verify_valid`: `m[i] = (0x21 + i) mod 256`.
pub fn valid_message() -> [u8; MESSAGE_SIZE] {
    array::from_fn(|i| (0x21 + i) as u8)
}

/// The 11 rejects in exact order, with their family and expected failing checks.
const REJECTS: [(&str, &str, &[Check]); 11] = [
    ("leaf_index", "changed_byte", &[Codeword, Root]),
    ("randomizer", "changed_byte", &[Codeword, Root]),
    ("first_chain_value", "changed_byte", &[Root]),
    ("last_chain_value", "changed_byte", &[Root]),
    ("first_path_node", "changed_byte", &[Root]),
    ("last_path_node", "changed_byte", &[Root]),
    ("root", "changed_byte", &[Codeword, Root]),
    ("public_param", "changed_byte", &[Codeword, Root]),
    ("message", "changed_byte", &[Codeword, Root]),
    ("digit_sum_159", "digit_sum", &[Codeword]),
    ("digit_sum_161", "digit_sum", &[Codeword]),
];

fn read_valid_fixture(dir: &Path) -> Input {
    let file = dir.join("known_answer.hex");
    let text = fs::read_to_string(&file).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
    let lines: Vec<&str> = text.lines().collect();
    let [pk_h, leaf_s, msg_h, sig_h] = lines[..] else {
        panic!("{}: expected 4 lines (pk, leaf, msg, sig)", file.display());
    };
    let key = unhex_bare(pk_h).expect("known_answer pk hex");
    let leaf = parse_canonical_u32(leaf_s).expect("known_answer leaf_index");
    let message = unhex_bare(msg_h).expect("known_answer message hex");
    let signature = unhex_bare(sig_h).expect("known_answer signature hex");
    assert_eq!(key.len(), KEY_SIZE);
    assert_eq!(leaf, LEAF);
    assert_eq!(message.as_slice(), &valid_message());
    assert_eq!(signature.len(), SIGNATURE_SIZE);
    Input {
        key,
        leaf,
        message,
        signature,
    }
}

fn read_rejects_fixture(dir: &Path) -> Vec<(String, Input)> {
    let file = dir.join("known_answer_rejects.hex");
    let text = fs::read_to_string(&file).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
    text.lines()
        .map(|line| {
            let parts: Vec<&str> = line.split_whitespace().collect();
            let [name, leaf_s, pk_h, msg_h, sig_h] = parts[..] else {
                panic!("{}: malformed reject line {line:?}", file.display());
            };
            let leaf = parse_canonical_u32(leaf_s).expect("reject leaf_index");
            let key = unhex_bare(pk_h).expect("reject pk hex");
            let message = unhex_bare(msg_h).expect("reject message hex");
            let signature = unhex_bare(sig_h).expect("reject signature hex");
            assert_eq!(key.len(), KEY_SIZE);
            assert_eq!(message.len(), MESSAGE_SIZE);
            assert_eq!(signature.len(), SIGNATURE_SIZE);
            (
                name.to_string(),
                Input {
                    key,
                    leaf,
                    message,
                    signature,
                },
            )
        })
        .collect()
}

/// Validates the curated golden witness by re-signing from `seed()` against the pinned root
/// and path, and emits all 12 `known_answer` cases under `verify/known_answer/`.
pub fn add(vectors: &mut Vectors, fixtures: &Path) -> Base {
    let dir = fixtures.join("known_answer");
    let valid_input = read_valid_fixture(&dir);
    let valid_case = Case::new(
        SUITE,
        "valid",
        "verify_valid",
        Kind::Range,
        Meant::Verifies,
        valid_input.clone(),
    );
    let base = Base::of(valid_case.clone());

    // Independently verify signing and witness from the public test seed against pinned root/path.
    let s = seed();
    let (param, sk_prf) = from_seed::key_values(&s, &RANGE);
    assert_eq!(param, base.signed.param(), "known_answer P mismatch");
    let root = base.signed.root();
    let one_time = OneTimeKey {
        param,
        leaf: LEAF,
        starts: from_seed::chain_starts(&param, &s, LEAF),
    };
    assert_eq!(
        one_time.root(&base.signed.signature.path),
        root,
        "known_answer path does not reach pinned root"
    );
    let r0 = from_seed::first_randomizer(&sk_prf, &param, LEAF, &base.signed.message);
    let expected_r = build::search_randomizer(
        &param,
        &root,
        LEAF,
        &base.signed.message,
        &r0,
        Pattern::CODEWORD,
    );
    assert_eq!(
        expected_r,
        scheme::be160_add(&r0, VALID_COUNTER),
        "known_answer counter mismatch"
    );
    let re_signed = one_time.sign_for(
        &root,
        &base.signed.message,
        &expected_r,
        &base.signed.signature.path,
    );
    assert_eq!(
        re_signed, base.signed.signature,
        "known_answer signature does not match re-signing from seed"
    );

    vectors.add(valid_case.clone());

    let rejects = read_rejects_fixture(&dir);
    let found_names: Vec<&str> = rejects.iter().map(|(n, _)| n.as_str()).collect();
    let expected_names: Vec<&str> = REJECTS.iter().map(|(n, _, _)| *n).collect();
    assert_eq!(
        found_names, expected_names,
        "unexpected reject inventory in known_answer_rejects.hex"
    );

    for ((name, input), (_, family, fails)) in rejects.into_iter().zip(REJECTS) {
        // Verify digit_sum re-openings reproduce exact counters and chain openings from `seed()`.
        if family == "digit_sum" {
            let (target_sum, counter) = match name.as_str() {
                "digit_sum_159" => (TARGET_SUM - 1, DIGIT_SUM_159_COUNTER),
                "digit_sum_161" => (TARGET_SUM + 1, DIGIT_SUM_161_COUNTER),
                other => panic!("unexpected digit_sum case {other}"),
            };
            let r = scheme::be160_add(&[0; N], counter);
            let digest = scheme::message_digest(&r, &param, &root, LEAF, &base.signed.message);
            let digits = scheme::digits(&digest);
            assert_eq!(
                digits.iter().map(|&d| usize::from(d)).sum::<usize>(),
                target_sum
            );
            let expected_sig = Signature {
                randomizer: r,
                values: array::from_fn(|i| one_time.value(i, usize::from(digits[i]))),
                path: base.signed.signature.path,
            };
            assert_eq!(input.leaf, LEAF);
            assert_eq!(input.key, valid_input.key);
            assert_eq!(input.message, valid_input.message);
            assert_eq!(input.signature, expected_sig.to_bytes());
        }
        let case = Case::new(
            SUITE,
            family,
            &format!("verify_reject_{name}"),
            Kind::Range,
            Meant::Fails(fails.to_vec()),
            input,
        )
        .based_on(&valid_case);
        vectors.add(case);
    }

    base
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::case::Openings;
    use crate::fixtures_dir;
    use crate::json::Json;
    use crate::scheme::{PATH_AT, RANDOMIZER_AT, VALUES_AT};

    fn cases() -> Vectors {
        let mut vectors = Vectors::default();
        add(&mut vectors, &fixtures_dir());
        vectors
    }

    #[test]
    fn entries_and_reject_diffs_match_spec() {
        let vectors = cases();
        let json = Json::parse(&vectors.cases_json()).unwrap();
        let entries = json.get("cases").unwrap().as_array().unwrap();
        assert_eq!(entries.len(), 12);

        let valid = &vectors.cases()[0].input;
        for (case, (name, family, _)) in vectors.cases()[1..].iter().zip(REJECTS) {
            if family == "changed_byte" {
                match name {
                    "leaf_index" => {
                        assert_eq!(case.input.leaf, valid.leaf ^ 1);
                        assert_eq!(case.input.key, valid.key);
                        assert_eq!(case.input.message, valid.message);
                        assert_eq!(case.input.signature, valid.signature);
                    }
                    "root" => {
                        assert_eq!(case.input.leaf, valid.leaf);
                        assert_eq!(case.input.key[0], valid.key[0] ^ 1);
                        assert_eq!(case.input.key[1..], valid.key[1..]);
                    }
                    "public_param" => {
                        assert_eq!(case.input.leaf, valid.leaf);
                        assert_eq!(case.input.key[N], valid.key[N] ^ 1);
                        assert_eq!(case.input.key[..N], valid.key[..N]);
                    }
                    "message" => {
                        assert_eq!(case.input.leaf, valid.leaf);
                        assert_eq!(case.input.message[0], valid.message[0] ^ 1);
                        assert_eq!(case.input.message[1..], valid.message[1..]);
                    }
                    other => {
                        let range = match other {
                            "randomizer" => RANDOMIZER_AT..VALUES_AT,
                            "first_chain_value" => VALUES_AT..VALUES_AT + N,
                            "last_chain_value" => PATH_AT - N..PATH_AT,
                            "first_path_node" => PATH_AT..PATH_AT + N,
                            "last_path_node" => SIGNATURE_SIZE - N..SIGNATURE_SIZE,
                            _ => panic!("{other}"),
                        };
                        let diff: Vec<usize> = (0..SIGNATURE_SIZE)
                            .filter(|&i| valid.signature[i] != case.input.signature[i])
                            .collect();
                        assert_eq!(diff.len(), 1, "{other}");
                        assert!(range.contains(&diff[0]), "{other} diff at {}", diff[0]);
                    }
                }
            } else {
                let trace = case.input.explain().trace.unwrap();
                assert_eq!(format!("digit_sum_{}", trace.sum), name);
                assert_eq!(
                    trace.reached(),
                    scheme::root_of(&valid.key[..].try_into().unwrap())
                );
            }
        }
    }

    #[test]
    fn openings_catches_the_two_digit_sum_reopenings_without_exemption() {
        let vectors = cases();
        assert_eq!(vectors.opened_once(), Ok(()));
        let mut openings = Openings::default();
        let results: Vec<_> = vectors
            .cases()
            .iter()
            .map(|case| openings.record(&case.path, &case.input).is_ok())
            .collect();
        let expected: Vec<_> = REJECTS
            .iter()
            .map(|(_, family, _)| *family != "digit_sum")
            .collect();
        assert!(results[0]);
        assert_eq!(results[1..], expected);
    }
}
