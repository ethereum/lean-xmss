//! The `root` suite: 160 cases testing root comparison, intermediate nodes, child ordering,
//! folded XOR differences, and zero-root early-exit behavior.

use crate::build::{self, OneTimeKey, Pattern};
use crate::bytes::labeled_message;
use crate::case::{Case, Input, Kind, Meant, Vectors};
use crate::explain::Check;
use crate::scheme::{self, Digest, HEIGHT, LeafIndex, N, PublicParam, TARGET_SUM};
use crate::suites::valid::{BASE_LEAVES, Valid, leaf_name};

pub const SUITE: &str = "root";

const BASE: &str = "leaf_00000000";

const PATH_LEAVES: [(&str, LeafIndex); 3] = [
    ("leaf_00000000", 0),
    ("bit_08", 0x0000_0100),
    ("leaf_a5c37e19", 0xa5c3_7e19),
];

const LEVELS_SWAPPED: [usize; 4] = [1, 16, 17, 32];

fn folded() -> [(&'static str, Digest); 5] {
    let every = |step: usize, bytes: &[u8]| -> Digest {
        std::array::from_fn(|i| {
            if i % step < bytes.len() {
                bytes[i % step]
            } else {
                0
            }
        })
    };
    [
        ("same_bit_in_both_halves", every(10, &[0x01])),
        (
            "same_bytes_in_both_halves",
            every(
                10,
                &[0x4b, 0xd2, 0x17, 0xe8, 0x39, 0xa6, 0x5c, 0xf1, 0x83, 0x64],
            ),
        ),
        ("same_bit_in_four_quarters", every(5, &[0x01])),
        (
            "same_bytes_in_four_quarters",
            every(5, &[0x9e, 0x27, 0xb5, 0x41, 0xc8]),
        ),
        ("same_bit_in_every_byte", every(1, &[0x01])),
    ]
}

fn build_with_wrong_root(
    label: &str,
    one_time: &OneTimeKey,
    path: [Digest; HEIGHT],
    wrong_root: Digest,
) -> Input {
    assert_ne!(
        wrong_root,
        one_time.root(&path),
        "{label}: wrong_root equals reached root"
    );
    let param = one_time.param;
    let leaf = one_time.leaf;
    let key = scheme::key_of(&wrong_root, &param);
    let message = labeled_message(&format!("{label} message"));
    let first = build::drawn(&format!("{label} randomizer"));
    let randomizer = build::search_randomizer(
        &param,
        &wrong_root,
        leaf,
        &message,
        &first,
        Pattern::CODEWORD,
    );
    let signature = one_time.sign_for(&wrong_root, &message, &randomizer, &path);
    Input::new(&key, leaf, &message, &signature.to_bytes())
}

fn built_root_case(
    label: &str,
    param: Option<PublicParam>,
    leaf: LeafIndex,
    wrong_root: impl FnOnce(&OneTimeKey, &[Digest; HEIGHT]) -> Digest,
) -> Input {
    let param = param.unwrap_or_else(|| build::drawn(&format!("{label} parameter")));
    let one_time = OneTimeKey::drawn(label, &param, leaf);
    let path = build::drawn_path(label);
    let wrong = wrong_root(&one_time, &path);
    build_with_wrong_root(label, &one_time, path, wrong)
}

pub fn add(vectors: &mut Vectors, valid: &Valid) {
    let root = || Meant::Fails(vec![Check::Root]);
    let base = valid.get(BASE);
    let zero_root = scheme::key_of(&[0; N], &base.signed.param());

    // Zero root with early-exit inputs: off-sum codeword, empty sig, 2259 B sig, 2261 B sig.
    {
        let label = "root not_codeword";
        let param = build::drawn(&format!("{label} parameter"));
        let leaf = BASE_LEAVES[0];
        let one_time = OneTimeKey::drawn(label, &param, leaf);
        let path = build::drawn_path(label);
        let wrong_root = [0; N];
        let key = scheme::key_of(&wrong_root, &param);
        let message = labeled_message(&format!("{label} message"));
        let first = build::drawn(&format!("{label} randomizer"));
        let randomizer = build::search_randomizer(
            &param,
            &wrong_root,
            leaf,
            &message,
            &first,
            Pattern::sum(TARGET_SUM - 1),
        );
        let signature = one_time.sign_for(&wrong_root, &message, &randomizer, &path);
        let input = Input::new(&key, leaf, &message, &signature.to_bytes());
        vectors.add(Case::new(
            SUITE,
            "zero_root_early_exit",
            "not_codeword",
            Kind::Built,
            Meant::Fails(vec![Check::Codeword, Check::Root]),
            input,
        ));
    }

    let signature = base.signed.signature.to_bytes();
    let size = || Meant::Fails(vec![Check::Size]);
    for (name, input) in [
        (
            "signature_0000_bytes",
            Input::new(&zero_root, base.signed.leaf, &base.signed.message, &[]),
        ),
        (
            "signature_2259_bytes",
            Input::new(
                &zero_root,
                base.signed.leaf,
                &base.signed.message,
                &signature[..signature.len() - 1],
            ),
        ),
        (
            "signature_2261_bytes",
            Input::new(
                &zero_root,
                base.signed.leaf,
                &base.signed.message,
                &[&signature[..], &[0]].concat(),
            ),
        ),
    ] {
        vectors.add(base.changed(SUITE, "zero_root_early_exit", name, size(), input));
    }

    for leaf in BASE_LEAVES {
        let name = format!("zero_root_{}", leaf_name(leaf));
        let input = built_root_case(&format!("root {name}"), None, leaf, |_, _| [0; N]);
        vectors.add(Case::new(
            SUITE,
            "zero_root",
            &name,
            Kind::Built,
            root(),
            input,
        ));
    }

    {
        let input = built_root_case("root zero_key", Some([0; N]), BASE_LEAVES[0], |_, _| [0; N]);
        vectors.add(Case::new(
            SUITE,
            "zero_key",
            "zero_key",
            Kind::Built,
            root(),
            input,
        ));
    }

    let leaf0_name = leaf_name(BASE_LEAVES[0]);
    for byte in 0..N {
        let name = format!("root_byte_{byte:02}_{leaf0_name}");
        let input = built_root_case(&format!("root {name}"), None, BASE_LEAVES[0], |ot, path| {
            let mut wrong = ot.root(path);
            wrong[byte] ^= 1 << (byte % 8);
            wrong
        });
        vectors.add(Case::new(
            SUITE,
            "changed_bit",
            &name,
            Kind::Built,
            root(),
            input,
        ));
    }
    for leaf in BASE_LEAVES {
        for (prefix, byte, bit) in [("root_first_bit", 0, 0x80), ("root_last_bit", N - 1, 0x01)] {
            let name = format!("{prefix}_{}", leaf_name(leaf));
            let input = built_root_case(&format!("root {name}"), None, leaf, |ot, path| {
                let mut wrong = ot.root(path);
                wrong[byte] ^= bit;
                wrong
            });
            vectors.add(Case::new(
                SUITE,
                "changed_bit",
                &name,
                Kind::Built,
                root(),
                input,
            ));
        }
    }
    for leaf in &BASE_LEAVES[1..] {
        for (prefix, byte, bit) in [("root_byte_00", 0, 0x01), ("root_byte_19", N - 1, 0x80)] {
            let name = format!("{prefix}_{}", leaf_name(*leaf));
            let input = built_root_case(&format!("root {name}"), None, *leaf, |ot, path| {
                let mut wrong = ot.root(path);
                wrong[byte] ^= bit;
                wrong
            });
            vectors.add(Case::new(
                SUITE,
                "changed_bit",
                &name,
                Kind::Built,
                root(),
                input,
            ));
        }
    }

    for (prefix, change) in folded() {
        let name = format!("{prefix}_{leaf0_name}");
        let input = built_root_case(&format!("root {name}"), None, BASE_LEAVES[0], |ot, path| {
            let mut wrong = ot.root(path);
            wrong.iter_mut().zip(change).for_each(|(a, b)| *a ^= b);
            wrong
        });
        vectors.add(Case::new(
            SUITE,
            "folded_halves",
            &name,
            Kind::Built,
            root(),
            input,
        ));
    }

    for (base_name, leaf) in PATH_LEAVES {
        for level in LEVELS_SWAPPED {
            let name = format!("swapped_children_{level:02}_{base_name}");
            let input = built_root_case(&format!("root {name}"), None, leaf, |ot, path| {
                ot.root_with_swap(path, level)
            });
            vectors.add(Case::new(
                SUITE,
                "swapped_children",
                &name,
                Kind::Built,
                root(),
                input,
            ));
        }

        let names_and_kind: Vec<(String, usize)> = std::iter::once(("leaf_hash".to_string(), 0))
            .chain((1..HEIGHT).map(|level| (format!("node_{level:02}"), level)))
            .chain(std::iter::once(("last_sibling".to_string(), HEIGHT)))
            .collect();
        for (prefix, which) in names_and_kind {
            let name = format!("{prefix}_{base_name}");
            let input = built_root_case(&format!("root {name}"), None, leaf, |ot, path| {
                let (leaf_hash, nodes) = ot.path_trace(path);
                match which {
                    0 => leaf_hash,
                    HEIGHT => path[HEIGHT - 1],
                    level => nodes[level - 1],
                }
            });
            vectors.add(Case::new(
                SUITE,
                "value_on_the_way",
                &name,
                Kind::Built,
                root(),
                input,
            ));
        }
    }

    for base in valid.bases() {
        let name = format!("swapped_halves_{}", base.name());
        let input = base.with_key(|key| key.rotate_left(N));
        vectors.add(base.changed(
            SUITE,
            "swapped_halves_of_key",
            &name,
            Meant::Rejected,
            input,
        ));

        let leaf = base.signed.leaf;
        let name = format!("under_old_root_siblings_filled_again_{}", base.name());
        let label = format!("root {name}");
        let param = build::drawn(&format!("{label} parameter"));
        let one_time = OneTimeKey::drawn(&label, &param, leaf);
        let old_path = build::drawn_path(&format!("{label} old"));
        let new_path = build::drawn_path(&format!("{label} new"));
        let old_root = one_time.root(&old_path);
        let input = build_with_wrong_root(&label, &one_time, new_path, old_root);
        vectors.add(Case::new(
            SUITE,
            "refilled",
            &name,
            Kind::Built,
            root(),
            input,
        ));
    }
    const _: () = assert!(BASE_LEAVES[0] == 0);
}
