//! Exhaustive suite inventory, per-case property checks, and determinism tests.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

use super::Signed;
use super::valid::Arms;
use crate::case::{Case, Input, Kind, Vectors};
use crate::explain::Check::{self, Codeword, Root, Size};
use crate::scheme::{
    self, Digest, HEIGHT, KEY_SIZE, LeafIndex, MESSAGE_SIZE, N, SIGNATURE_SIZE, TARGET_SUM,
};

pub fn shared() -> &'static Vectors {
    static ALL: OnceLock<Vectors> = OnceLock::new();
    ALL.get_or_init(|| super::all(&crate::fixtures_dir()))
}

const BASES: [(&str, LeafIndex); 3] = [
    ("leaf_00000000", 0),
    ("leaf_ffffffff", 0xffff_ffff),
    ("leaf_a5c37e19", 0xa5c3_7e19),
];

const PATH_BASES: [(&str, LeafIndex); 3] = [
    ("leaf_00000000", 0),
    ("bit_08", 0x0000_0100),
    ("leaf_a5c37e19", 0xa5c3_7e19),
];

const KNOWN_VALID: &str = "verify/known_answer/verify_valid";

fn case(path: &str) -> &'static Case {
    shared()
        .cases()
        .iter()
        .find(|case| case.path == path)
        .unwrap_or_else(|| panic!("no case {path}"))
}

fn valid(name: &str) -> &'static Case {
    case(&format!("verify/valid/{name}"))
}

fn name(case: &Case) -> &str {
    case.path.rsplit('/').next().unwrap()
}

fn base(case: &Case) -> &'static Case {
    self::case(
        case.base
            .as_deref()
            .unwrap_or_else(|| panic!("{} has no base", case.path)),
    )
}

fn signed(case: &Case) -> Signed {
    Signed::of(&case.input)
}

fn fails(case: &Case) -> Vec<Check> {
    case.input.explain().fails
}

fn change_of<'a>(case: &'a Case, bases: &[&str]) -> (&'a str, &'static Case) {
    let base = base(case);
    let base_name = name(base);
    assert!(
        bases.contains(&base_name),
        "{} is a change of {base_name}",
        case.path
    );
    let change = name(case)
        .strip_suffix(base_name)
        .and_then(|rest| rest.strip_suffix('_'));
    (
        change.unwrap_or_else(|| panic!("{} isn't named after {base_name}", case.path)),
        base,
    )
}

fn split_leaf_tag<'a>(case: &'a Case, tags: &[(&str, LeafIndex)]) -> (&'a str, LeafIndex) {
    let case_name = name(case);
    for &(tag, leaf) in tags {
        if let Some(prefix) = case_name
            .strip_suffix(tag)
            .and_then(|rest| rest.strip_suffix('_'))
        {
            return (prefix, leaf);
        }
    }
    panic!("{} doesn't end with one of {:?}", case.path, tags);
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Part {
    Root,
    Param,
    Index,
    Message,
    Randomizer,
    Value(usize),
    Sibling(usize),
}

/// Offsets in raw record `key (40) || BE32(e) (4) || message (40) || signature (2,260)`.
const INDEX_AT: usize = 40;
const MESSAGE_AT: usize = 44;
const RANDOMIZER_AT: usize = 84;
const VALUES_AT: usize = 104;
const PATH_AT: usize = 1704;
const END: usize = 2344;

fn part_at(offset: usize) -> Part {
    match offset {
        0..20 => Part::Root,
        20..INDEX_AT => Part::Param,
        INDEX_AT..MESSAGE_AT => Part::Index,
        MESSAGE_AT..RANDOMIZER_AT => Part::Message,
        RANDOMIZER_AT..VALUES_AT => Part::Randomizer,
        VALUES_AT..PATH_AT => Part::Value((offset - VALUES_AT) / N),
        PATH_AT..END => Part::Sibling((offset - PATH_AT) / N + 1),
        _ => panic!("no byte {offset}"),
    }
}

fn whole(input: &Input) -> Vec<u8> {
    let whole = [
        &input.key[..],
        &input.leaf.to_be_bytes()[..],
        &input.message[..],
        &input.signature[..],
    ]
    .concat();
    assert_eq!(whole.len(), END);
    whole
}

fn changed_bits(case: &Case) -> Vec<(usize, u8)> {
    let (old, new) = (whole(&base(case).input), whole(&case.input));
    (0..END)
        .filter(|&i| old[i] != new[i])
        .map(|i| (i, old[i] ^ new[i]))
        .collect()
}

fn changed_parts(case: &Case) -> Vec<Part> {
    let parts: BTreeSet<Part> = changed_bits(case)
        .iter()
        .map(|(at, _)| part_at(*at))
        .collect();
    parts.into_iter().collect()
}

fn end_of(change: &str, prefix: &str, at: usize, size: usize) -> Option<Vec<(usize, u8)>> {
    match change.strip_prefix(prefix)? {
        "_first_byte" => Some(vec![(at, 0x01)]),
        "_last_byte" => Some(vec![(at + size - 1, 0x80)]),
        _ => None,
    }
}

fn folded(signed: &Signed, swapped: Option<usize>) -> Digest {
    let (param, leaf) = (signed.param(), u64::from(signed.leaf));
    let mut node = signed.trace().leaf;
    for level in 1..=HEIGHT {
        let sibling = signed.signature.path[level - 1];
        let mut children = [node, sibling];
        if (leaf >> (level - 1)) % 2 == 1 {
            children.reverse();
        }
        if swapped == Some(level) {
            children.reverse();
        }
        node = scheme::node(&param, level, (leaf >> level) as u32, &children);
    }
    node
}

const FAMILIES: [(&str, &[&str]); 10] = [
    ("known_answer", &["valid", "changed_byte", "digit_sum"]),
    (
        "valid",
        &[
            "bit",
            "all_but_bit",
            "low_ones",
            "high_ones",
            "named",
            "drawn",
            "arms_leaf0",
            "range",
            "top_split",
            "unusual_bytes",
            "zero_in_root",
            "digest_byte",
            "from_starts",
            "refilled",
        ],
    ),
    ("leaf_index", &["changed_bit", "reversed_bytes"]),
    (
        "codeword",
        &[
            "off_by_one",
            "bit_of_sum",
            "low_bits_of_sum",
            "steps",
            "wrong_constant",
        ],
    ),
    (
        "tampered",
        &[
            "randomizer_bit",
            "message_bit",
            "parameter_bit",
            "other_codeword",
            "chain_value_bit",
            "sibling_bit",
            "other_key",
            "other_message",
        ],
    ),
    (
        "transplant",
        &[
            "walked_chain",
            "swapped_chain_values",
            "swapped_siblings",
            "two_signatures",
        ],
    ),
    (
        "root",
        &[
            "zero_root_early_exit",
            "zero_root",
            "zero_key",
            "changed_bit",
            "folded_halves",
            "swapped_children",
            "value_on_the_way",
            "swapped_halves_of_key",
            "refilled",
        ],
    ),
    ("length", &["shorter", "longer", "key_or_message"]),
    ("degenerate", &["same_byte"]),
    ("shared_key", &["next_leaf", "two_signatures"]),
];

fn expected_names() -> BTreeMap<(&'static str, &'static str), Vec<String>> {
    let mut names: BTreeMap<(&str, &str), Vec<String>> = BTreeMap::new();
    let mut add =
        |suite, family, name: String| names.entry((suite, family)).or_default().push(name);
    let bases = BASES.map(|(name, _)| name);
    let ends = ["first_byte", "last_byte"];

    add("known_answer", "valid", "verify_valid".to_string());
    for part in [
        "leaf_index",
        "randomizer",
        "first_chain_value",
        "last_chain_value",
        "first_path_node",
        "last_path_node",
        "root",
        "public_param",
        "message",
    ] {
        add(
            "known_answer",
            "changed_byte",
            format!("verify_reject_{part}"),
        );
    }
    add(
        "known_answer",
        "digit_sum",
        "verify_reject_digit_sum_159".to_string(),
    );
    add(
        "known_answer",
        "digit_sum",
        "verify_reject_digit_sum_161".to_string(),
    );

    for k in 0..32 {
        add("valid", "bit", format!("bit_{k:02}"));
        add("valid", "all_but_bit", format!("all_but_bit_{k:02}"));
        add("valid", "drawn", format!("drawn_{k:02}"));
    }
    for k in 2..=30 {
        add("valid", "low_ones", format!("low_ones_{k:02}"));
        add("valid", "high_ones", format!("high_ones_{k:02}"));
    }
    for leaf in [
        "00000000", "ffffffff", "a5c37e19", "55555555", "aaaaaaaa", "5a5a5a5a", "a5a5a5a5",
        "00ff00ff", "ff00ff00", "01020304", "12345678", "deadbeef", "00000180", "00018000",
        "01800000", "80000001",
    ] {
        add("valid", "named", format!("leaf_{leaf}"));
    }
    (0..16).for_each(|i| add("valid", "range", format!("range_{i:02}")));
    (0..2).for_each(|i| add("valid", "top_split", format!("top_split_{i}")));
    for name in [
        "randomizer_zeros",
        "randomizer_ones",
        "message_zeros",
        "message_ones",
        "chain_values_zeros",
        "siblings_zeros",
        "last_sibling_zeros",
        "siblings_equal_to_nodes",
        "parameter_zeros",
        "parameter_ones",
        "all_ones",
    ] {
        add("valid", "unusual_bytes", name.to_string());
    }
    add("valid", "zero_in_root", "root_first_byte_zero".to_string());
    add("valid", "zero_in_root", "root_last_byte_zero".to_string());
    add("valid", "digest_byte", "digest_byte_40".to_string());
    for base in bases {
        add("valid", "from_starts", format!("from_starts_{base}"));
        add("valid", "refilled", format!("siblings_filled_again_{base}"));
    }

    for base in bases {
        (0..32).for_each(|k| add("leaf_index", "changed_bit", format!("bit_{k:02}_{base}")));
    }
    add(
        "leaf_index",
        "reversed_bytes",
        "reversed_leaf_01020304".to_string(),
    );

    let three = ["leaf_00000000", "leaf_ffffffff", "leaf_a5c37e19"];
    let two = ["leaf_00000000", "leaf_a5c37e19"];
    for (family, sums, leaves) in [
        ("off_by_one", &[159, 161][..], &three[..]),
        ("bit_of_sum", &[162, 164, 168, 128], &two),
        ("low_bits_of_sum", &[96, 144], &two),
        ("steps", &[80], &two),
        ("wrong_constant", &[100], &two),
    ] {
        for sum in sums {
            leaves
                .iter()
                .for_each(|leaf| add("codeword", family, format!("sum_{sum:03}_{leaf}")));
        }
    }

    for base in bases {
        for end in ends {
            add(
                "tampered",
                "randomizer_bit",
                format!("randomizer_{end}_{base}"),
            );
            add("tampered", "message_bit", format!("message_{end}_{base}"));
            add(
                "tampered",
                "parameter_bit",
                format!("parameter_{end}_{base}"),
            );
        }
        add(
            "tampered",
            "other_codeword",
            format!("other_codeword_{base}"),
        );
        for chain in [0, 1, 3, 4, 39, 40, 63, 64, 75, 76, 78, 79] {
            for end in ends {
                add(
                    "tampered",
                    "chain_value_bit",
                    format!("chain_{chain:02}_{end}_{base}"),
                );
            }
        }
        for level in [1, 2, 15, 16, 17, 31, 32] {
            for end in ends {
                add(
                    "tampered",
                    "sibling_bit",
                    format!("sibling_{level:02}_{end}_{base}"),
                );
            }
        }
        add(
            "tampered",
            "sibling_bit",
            format!("last_sibling_zeros_{base}"),
        );
        add("tampered", "other_key", format!("other_seed_{base}"));
        add("tampered", "other_key", format!("other_range_{base}"));
        add("tampered", "other_message", format!("other_message_{base}"));
    }

    for base in bases {
        for digit in 0..3 {
            add(
                "transplant",
                "walked_chain",
                format!("next_step_digit_{digit}_{base}"),
            );
        }
        for digit in 0..2 {
            add(
                "transplant",
                "walked_chain",
                format!("end_digit_{digit}_{base}"),
            );
        }
        for digit in 1..=3 {
            add(
                "transplant",
                "walked_chain",
                format!("step_before_digit_{digit}_from_starts_{base}"),
            );
        }
        for (a, b) in [("00", "01"), ("00", "79"), ("39", "40")] {
            add(
                "transplant",
                "swapped_chain_values",
                format!("chains_{a}_{b}_{base}"),
            );
        }
        for (a, b) in [("01", "02"), ("16", "17"), ("31", "32")] {
            add(
                "transplant",
                "swapped_siblings",
                format!("siblings_{a}_{b}_{base}"),
            );
        }
    }
    let moved = ["path", "chain_values", "randomizer", "index"];
    for (suite, a, b) in [
        ("transplant", "range_00", "range_01"),
        ("transplant", "top_split_0", "top_split_1"),
        ("shared_key", "verify_valid", "leaf_00000265"),
    ] {
        for (into, from) in [(a, b), (b, a)] {
            for part in moved {
                add(
                    suite,
                    "two_signatures",
                    format!("{part}_of_{from}_in_{into}"),
                );
            }
        }
    }
    add("shared_key", "next_leaf", "leaf_00000265".to_string());

    add("root", "zero_root_early_exit", "not_codeword".to_string());
    for size in ["0000", "2259", "2261"] {
        add(
            "root",
            "zero_root_early_exit",
            format!("signature_{size}_bytes"),
        );
    }
    add("root", "zero_key", "zero_key".to_string());
    (0..N).for_each(|byte| {
        add(
            "root",
            "changed_bit",
            format!("root_byte_{byte:02}_{}", bases[0]),
        )
    });
    for base in bases {
        add("root", "zero_root", format!("zero_root_{base}"));
        add("root", "changed_bit", format!("root_first_bit_{base}"));
        add("root", "changed_bit", format!("root_last_bit_{base}"));
        add(
            "root",
            "swapped_halves_of_key",
            format!("swapped_halves_{base}"),
        );
        add(
            "root",
            "refilled",
            format!("under_old_root_siblings_filled_again_{base}"),
        );
    }
    for base in &bases[1..] {
        add("root", "changed_bit", format!("root_byte_00_{base}"));
        add("root", "changed_bit", format!("root_byte_19_{base}"));
    }
    for name in [
        "same_bit_in_both_halves",
        "same_bytes_in_both_halves",
        "same_bit_in_four_quarters",
        "same_bytes_in_four_quarters",
        "same_bit_in_every_byte",
    ] {
        add("root", "folded_halves", format!("{name}_{}", bases[0]));
    }
    for (base, _) in PATH_BASES {
        for level in [1, 16, 17, 32] {
            add(
                "root",
                "swapped_children",
                format!("swapped_children_{level:02}_{base}"),
            );
        }
        add("root", "value_on_the_way", format!("leaf_hash_{base}"));
        (1..=31).for_each(|l| add("root", "value_on_the_way", format!("node_{l:02}_{base}")));
        add("root", "value_on_the_way", format!("last_sibling_{base}"));
    }

    add("length", "shorter", "without_last_byte".to_string());
    add("length", "shorter", "without_last_sibling".to_string());
    for added in ["0001", "0020", "0032", "0256", "2260"] {
        add("length", "longer", format!("more_{added}_zeros"));
        add("length", "longer", format!("more_{added}_ones"));
    }
    add("length", "longer", "signature_twice".to_string());
    for name in [
        "key_39_bytes",
        "key_41_bytes",
        "key_32_bytes",
        "message_39_bytes",
        "message_41_bytes",
        "message_32_bytes",
        "empty_signature",
    ] {
        add("length", "key_or_message", name.to_string());
    }
    add("degenerate", "same_byte", "zeros".to_string());
    add("degenerate", "same_byte", "ones".to_string());
    names
}

/// Frozen inventory: 760 total (235 valid, 525 false, 23 size), exact suite/family order.
#[test]
fn frozen_inventory_suites_families_and_names() {
    let cases = shared().cases();
    assert_eq!(cases.len(), 760);
    let valid_count = cases.iter().filter(|c| c.input.verify()).count();
    let size_count = cases.iter().filter(|c| fails(c) == [Size]).count();
    assert_eq!(valid_count, 235);
    assert_eq!(cases.len() - valid_count, 525);
    assert_eq!(size_count, 23);

    let mut found: Vec<(&str, Vec<&str>)> = Vec::new();
    let mut names: BTreeMap<(&str, &str), Vec<String>> = BTreeMap::new();
    let mut suite_counts: BTreeMap<&str, usize> = BTreeMap::new();
    for case in cases {
        let (suite, family) = (case.suite.as_str(), case.family.as_str());
        *suite_counts.entry(suite).or_default() += 1;
        if found.last().is_none_or(|(last, _)| *last != suite) {
            assert!(
                found.iter().all(|(other, _)| *other != suite),
                "{suite} is in two places"
            );
            found.push((suite, Vec::new()));
        }
        let families = &mut found.last_mut().unwrap().1;
        if families.last() != Some(&family) {
            assert!(
                !families.contains(&family),
                "{suite}/{family} is in two places"
            );
            families.push(family);
        }
        assert_eq!(case.path, format!("verify/{suite}/{}", name(case)));
        names
            .entry((suite, family))
            .or_default()
            .push(name(case).to_string());
    }

    assert_eq!(
        suite_counts,
        BTreeMap::from([
            ("known_answer", 12),
            ("valid", 233),
            ("leaf_index", 97),
            ("codeword", 22),
            ("tampered", 147),
            ("transplant", 58),
            ("root", 160),
            ("length", 20),
            ("degenerate", 2),
            ("shared_key", 9),
        ])
    );

    let expected: Vec<(&str, Vec<&str>)> = FAMILIES
        .iter()
        .map(|(suite, families)| (*suite, families.to_vec()))
        .collect();
    assert_eq!(found, expected);

    let arms = names.remove(&("valid", "arms_leaf0")).unwrap();
    assert_eq!(arms.len(), 25);
    let numbered: Vec<String> = (0..arms.len())
        .map(|i| format!("arms_leaf0_{i:02}"))
        .collect();
    assert_eq!(arms, numbered);

    for (family, mut expected) in expected_names() {
        let mut found = names.remove(&family).unwrap_or_default();
        found.sort();
        expected.sort();
        assert_eq!(found, expected, "{family:?}");
    }
    assert_eq!(names.into_keys().collect::<Vec<_>>(), []);

    // Unique paths across all cases (the one known payload duplicate is
    // `verify/known_answer/verify_reject_leaf_index` and
    // `verify/shared_key/index_of_leaf_00000265_in_verify_valid`).
    let unique_paths: BTreeSet<&str> = cases.iter().map(|c| c.path.as_str()).collect();
    assert_eq!(unique_paths.len(), cases.len());
    assert_eq!(
        case("verify/known_answer/verify_reject_leaf_index").input,
        case("verify/shared_key/index_of_leaf_00000265_in_verify_valid").input
    );
}

#[test]
fn only_the_valid_cases_verify() {
    for case in shared().cases() {
        let verifies = matches!(
            (case.suite.as_str(), case.family.as_str()),
            ("valid", _) | ("shared_key", "next_leaf") | ("known_answer", "valid")
        );
        assert_eq!(case.input.verify(), verifies, "{}", case.path);
        assert_eq!(fails(case).is_empty(), verifies, "{}", case.path);
    }
}

#[test]
fn the_leaves_of_the_valid_families() {
    let leaf = |name: &str| signed(valid(name)).leaf;
    for k in 0..32 {
        assert_eq!(leaf(&format!("bit_{k:02}")), 1 << k);
        assert_eq!(leaf(&format!("all_but_bit_{k:02}")), u32::MAX ^ (1 << k));
    }
    for k in 2..=30 {
        assert_eq!(u64::from(leaf(&format!("low_ones_{k:02}"))), (1 << k) - 1);
        assert_eq!(
            u64::from(leaf(&format!("high_ones_{k:02}"))),
            (1 << 32) - (1 << k)
        );
    }
    let mut single = Vec::new();
    for case in shared().cases().iter().filter(|case| case.suite == "valid") {
        let leaf = signed(case).leaf;
        match case.family.as_str() {
            "named" | "from_starts" | "refilled" => {
                let leaf_name = name(case).rsplit('_').next().unwrap();
                assert_eq!(format!("{leaf:08x}"), leaf_name, "{}", case.path);
            }
            "arms_leaf0" => assert_eq!(leaf, 0),
            _ => {}
        }
        if [
            "bit",
            "all_but_bit",
            "low_ones",
            "high_ones",
            "named",
            "drawn",
        ]
        .contains(&case.family.as_str())
        {
            assert_eq!(case.kind, Kind::Pruned);
            single.push((leaf, case.input.key.clone()));
        }
    }
    let leaves: BTreeSet<_> = single.iter().map(|(leaf, _)| *leaf).collect();
    let keys: BTreeSet<_> = single.iter().map(|(_, key)| key.clone()).collect();
    assert_eq!((leaves.len(), keys.len()), (170, 170));
}

#[test]
fn the_keys_over_a_range() {
    let range: Vec<_> = (0..16).map(|i| valid(&format!("range_{i:02}"))).collect();
    let leaves: Vec<_> = range.iter().map(|case| signed(case).leaf).collect();
    assert!(leaves.is_sorted() && leaves.iter().collect::<BTreeSet<_>>().len() == 16);
    assert_eq!((leaves[0], leaves[1], leaves[15]), (0, 1, 0xffff));
    assert!(
        range
            .iter()
            .all(|case| case.input.key == range[0].input.key)
    );
    assert!(range.iter().all(|case| case.kind == Kind::Range));

    let top: Vec<_> = (0..2)
        .map(|i| signed(valid(&format!("top_split_{i}"))))
        .collect();
    assert_eq!((top[0].leaf, top[1].leaf), (0x7fff_ffff, 0x8000_0000));
    assert_eq!(top[0].key, top[1].key);
    assert_eq!(top[0].signature.path[31], top[1].trace().nodes[30]);
    assert_eq!(top[1].signature.path[31], top[0].trace().nodes[30]);
}

#[test]
fn the_320_arms_are_taken_at_leaf_0_and_elsewhere() {
    let (mut at_zero, mut elsewhere) = (Arms::default(), Arms::default());
    let mut pruned_at_zero = Arms::default();
    pruned_at_zero.take(&signed(valid("leaf_00000000")).trace().digits);
    for case in shared().cases().iter().filter(|case| case.suite == "valid") {
        let signed = signed(case);
        let digits = signed.trace().digits;
        match signed.leaf {
            0 => at_zero.take(&digits),
            _ => elsewhere.take(&digits),
        };
        if case.family == "arms_leaf0" {
            assert!(pruned_at_zero.take(&digits) > 0, "{}", case.path);
        }
    }
    assert!(at_zero.all() && elsewhere.all() && pruned_at_zero.all());
}

#[test]
fn the_built_cases_of_valid() {
    let (zeros, ones) = ([0x00; N], [0xff; N]);
    let get = |name: &str| {
        let case = valid(name);
        assert_eq!(case.kind, Kind::Built, "{name}");
        signed(case)
    };
    let at = |name: &str, leaf: LeafIndex| {
        let signed = get(name);
        assert_eq!(signed.leaf, leaf, "{name}");
        signed
    };
    let (first, last) = (0, 0xffff_ffff);
    assert_eq!(at("randomizer_zeros", first).signature.randomizer, zeros);
    assert_eq!(at("randomizer_ones", last).signature.randomizer, ones);
    assert_eq!(at("message_zeros", first).message, [0x00; MESSAGE_SIZE]);
    assert_eq!(at("message_ones", last).message, [0xff; MESSAGE_SIZE]);
    assert_eq!(at("siblings_zeros", first).signature.path, [zeros; HEIGHT]);
    assert_eq!(at("last_sibling_zeros", first).signature.path[31], zeros);
    assert_eq!(at("parameter_zeros", first).param(), zeros);
    assert_eq!(at("parameter_ones", last).param(), ones);
    assert!(at("digest_byte_40", first).trace().digest.contains(&0x40));
}

#[test]
fn the_cases_of_leaf_index() {
    let bases = BASES.map(|(name, _)| name);
    for case in shared()
        .cases()
        .iter()
        .filter(|case| case.suite == "leaf_index")
    {
        assert_eq!(changed_parts(case), [Part::Index], "{}", case.path);
        assert_eq!(
            case.input.signature,
            base(case).input.signature,
            "{}",
            case.path
        );
        assert!(fails(case).contains(&Root));
        let leaf = signed(case).leaf;
        match case.family.as_str() {
            "changed_bit" => {
                let (change, base) = change_of(case, &bases);
                let bit: u32 = change.strip_prefix("bit_").unwrap().parse().unwrap();
                assert_eq!(leaf, signed(base).leaf ^ (1 << bit), "{}", case.path);
            }
            _ => {
                let (_, base) = change_of(case, &["leaf_01020304"]);
                assert_eq!((signed(base).leaf, leaf), (0x0102_0304, 0x0403_0201));
            }
        }
    }
}

#[test]
fn the_cases_of_codeword() {
    let mut count = 0;
    for case in shared()
        .cases()
        .iter()
        .filter(|case| case.suite == "codeword")
    {
        count += 1;
        assert_eq!(fails(case), [Codeword], "{}", case.path);
        assert_eq!((case.kind, &case.base), (Kind::Built, &None));
        let (signed, name) = (signed(case), name(case));
        let trace = signed.trace();
        assert_eq!(trace.reached(), signed.root());
        let (what, leaf) = name.rsplit_once("_leaf_").unwrap();
        assert_eq!(format!("{:08x}", signed.leaf), leaf, "{name}");
        let sum: usize = what.strip_prefix("sum_").unwrap().parse().unwrap();
        assert_eq!(trace.sum, sum, "{name}");
        assert_ne!(trace.sum, TARGET_SUM);
    }
    assert_eq!(count, 22);
}

#[test]
fn the_cases_of_tampered() {
    let bases = BASES.map(|(name, _)| name);
    for case in shared()
        .cases()
        .iter()
        .filter(|case| case.suite == "tampered")
    {
        let (change, base) = change_of(case, &bases);
        assert_eq!(case.input.leaf, base.input.leaf, "{}", case.path);
        let path = &case.path;
        let bits = changed_bits(case);
        let one_bit = |prefix: &str, at: usize, size: usize| {
            let expected = end_of(change, prefix, at, size);
            assert_eq!(Some(&bits), expected.as_ref(), "{path}");
        };
        let both = vec![Codeword, Root];
        match case.family.as_str() {
            "randomizer_bit" => {
                one_bit("randomizer", RANDOMIZER_AT, N);
                assert_eq!(fails(case), both, "{path}");
            }
            "message_bit" => {
                one_bit("message", MESSAGE_AT, MESSAGE_SIZE);
                assert_eq!(fails(case), both, "{path}");
            }
            "parameter_bit" => {
                one_bit("parameter", N, N);
                assert_eq!(fails(case), both, "{path}");
            }
            "other_codeword" => {
                assert_eq!(changed_parts(case), [Part::Randomizer], "{path}");
                assert_eq!(signed(case).trace().sum, TARGET_SUM, "{path}");
                assert_eq!(fails(case), [Root], "{path}");
            }
            "chain_value_bit" => {
                let chain: usize = change[6..8].parse().unwrap();
                one_bit(&format!("chain_{chain:02}"), VALUES_AT + N * chain, N);
                assert_eq!(fails(case), [Root], "{path}");
            }
            "sibling_bit" if change == "last_sibling_zeros" => {
                assert_eq!(changed_parts(case), [Part::Sibling(32)], "{path}");
                assert_eq!(signed(case).signature.path[31], [0; N]);
                assert_eq!(fails(case), [Root], "{path}");
            }
            "sibling_bit" => {
                let level: usize = change[8..10].parse().unwrap();
                one_bit(&format!("sibling_{level:02}"), PATH_AT + N * (level - 1), N);
                assert_eq!(fails(case), [Root], "{path}");
            }
            "other_key" => {
                assert_eq!(changed_parts(case), [Part::Root, Part::Param], "{path}");
                assert_eq!(fails(case), both, "{path}");
            }
            "other_message" => {
                assert_eq!(changed_parts(case), [Part::Message], "{path}");
                assert_eq!(fails(case), both, "{path}");
            }
            family => panic!("{family}"),
        }
    }
}

#[test]
fn the_cases_of_transplant_and_shared_key() {
    let pairs = [
        ("transplant", valid("range_00"), valid("range_01")),
        ("transplant", valid("top_split_0"), valid("top_split_1")),
        (
            "shared_key",
            case(KNOWN_VALID),
            case("verify/shared_key/leaf_00000265"),
        ),
    ];
    let mut count = 0;
    for (suite, a, b) in pairs {
        assert_eq!(a.input.key, b.input.key);
        assert_eq!(signed(a).leaf.abs_diff(signed(b).leaf), 1);
        for (into, from) in [(a, b), (b, a)] {
            let (kept, other) = (signed(into), signed(from));
            let siblings_that_differ: Vec<Part> = (1..=HEIGHT)
                .filter(|l| kept.signature.path[l - 1] != other.signature.path[l - 1])
                .map(Part::Sibling)
                .collect();
            for part in ["path", "chain_values", "randomizer", "index"] {
                let path = format!("verify/{suite}/{part}_of_{}_in_{}", name(from), name(into));
                let case = self::case(&path);
                count += 1;
                let new = signed(case);
                let (parts, expected) = (changed_parts(case), fails(case));
                match part {
                    "path" => {
                        assert_eq!(new.signature.path, other.signature.path, "{path}");
                        assert_eq!(parts, siblings_that_differ, "{path}");
                        assert_eq!(expected, [Root], "{path}");
                    }
                    "chain_values" => {
                        assert_eq!(new.signature.values, other.signature.values, "{path}");
                        assert_eq!(expected, [Root], "{path}");
                    }
                    "randomizer" => {
                        assert_eq!(new.signature.randomizer, other.signature.randomizer);
                        assert_eq!(parts, [Part::Randomizer], "{path}");
                        assert_eq!(expected, [Codeword, Root], "{path}");
                    }
                    _ => {
                        assert_eq!(new.leaf, other.leaf, "{path}");
                        assert_eq!(parts, [Part::Index], "{path}");
                        assert_eq!(expected, [Codeword, Root], "{path}");
                    }
                }
            }
        }
    }
    assert_eq!(count, 24);
}

#[test]
fn the_cases_of_root_length_and_degenerate() {
    let bases = BASES.map(|(name, _)| name);
    for case in shared().cases().iter().filter(|case| case.suite == "root") {
        let path = &case.path;
        let family = case.family.as_str();
        if family == "zero_root_early_exit" {
            continue;
        }
        if family == "swapped_halves_of_key" {
            let (_, base) = change_of(case, &bases);
            let key = [&base.input.key[N..], &base.input.key[..N]].concat();
            assert_eq!(case.input.key, key, "{path}");
            assert_eq!(fails(case), [Codeword, Root], "{path}");
            continue;
        }
        assert_eq!(case.kind, Kind::Built, "{path}");
        assert_eq!(fails(case), [Root], "{path}");
        let s = signed(case);
        let trace = s.trace();
        assert!(trace.codeword(), "{path}");
        if family == "swapped_children" {
            let (change, leaf) = split_leaf_tag(case, &PATH_BASES);
            assert_eq!(s.leaf, leaf, "{path}");
            let level: usize = change
                .strip_prefix("swapped_children_")
                .unwrap()
                .parse()
                .unwrap();
            assert_eq!(s.root(), folded(&s, Some(level)), "{path}");
        }
    }

    // Zero-root early-exit lengths (0, 2259, 2261).
    for (name, len) in [
        ("signature_0000_bytes", 0usize),
        ("signature_2259_bytes", 2259),
        ("signature_2261_bytes", 2261),
    ] {
        let c = case(&format!("verify/root/{name}"));
        assert_eq!(c.input.signature.len(), len);
        assert_eq!(c.input.key[..N], [0; N]);
        assert_eq!(fails(c), [Size]);
    }

    // Degenerate cases.
    for (name, byte, leaf) in [("zeros", 0x00u8, 0u32), ("ones", 0xffu8, u32::MAX)] {
        let c = case(&format!("verify/degenerate/{name}"));
        assert_eq!(c.input.key, vec![byte; KEY_SIZE]);
        assert_eq!(c.input.leaf, leaf);
        assert_eq!(c.input.message, vec![byte; MESSAGE_SIZE]);
        assert_eq!(c.input.signature, vec![byte; SIGNATURE_SIZE]);
        assert_eq!(fails(c), [Codeword, Root]);
    }
}

#[test]
fn each_format_names_its_families() {
    let suites: Vec<&str> = FAMILIES.iter().map(|(suite, _)| *suite).collect();
    assert_eq!(super::FORMATS.map(|(suite, _)| suite).to_vec(), suites);
    for (suite, families) in &FAMILIES {
        let path = format!("verify/{suite}/format.md");
        let text = String::from_utf8(shared().file(&path).unwrap().to_vec()).unwrap();
        for family in *families {
            assert!(
                text.contains(&format!("`{family}`")),
                "{path} doesn't name {family}"
            );
        }
        assert!(
            text.ends_with('\n') && !text.contains("placeholder"),
            "{path}"
        );
    }
}

#[test]
fn a_base_is_a_case_that_verifies() {
    for case in shared().cases() {
        let Some(base) = &case.base else { continue };
        let base = self::case(base);
        assert!(fails(base).is_empty(), "{}", case.path);
        assert_ne!(case.input, base.input, "{} equals its base", case.path);
    }
}
