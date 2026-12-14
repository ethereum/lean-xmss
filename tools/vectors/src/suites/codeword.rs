//! The `codeword` suite: 22 root-reaching signatures whose digest sum is not 160.

use crate::build::{self, OneTimeKey, Pattern};
use crate::bytes::labeled_message;
use crate::case::{Case, Input, Kind, Meant, Vectors};
use crate::explain::Check;
use crate::scheme::{self, LeafIndex};
use crate::suites::valid::{BASE_LEAVES, leaf_name};

pub const SUITE: &str = "codeword";

const OTHER_LEAVES: [LeafIndex; 2] = [BASE_LEAVES[0], BASE_LEAVES[2]];

const SUMS: [(&str, &[usize], &[LeafIndex]); 5] = [
    ("off_by_one", &[159, 161], &BASE_LEAVES),
    ("bit_of_sum", &[162, 164, 168, 128], &OTHER_LEAVES),
    ("low_bits_of_sum", &[96, 144], &OTHER_LEAVES),
    ("steps", &[80], &OTHER_LEAVES),
    ("wrong_constant", &[100], &OTHER_LEAVES),
];

fn built(name: &str, leaf: LeafIndex, pattern: Pattern) -> Input {
    let label = format!("codeword {name}");
    let param = build::drawn(&format!("{label} parameter"));
    let one_time = OneTimeKey::drawn(&label, &param, leaf);
    let path = build::drawn_path(&label);
    let root = one_time.root(&path);
    let key = scheme::key_of(&root, &param);
    let message = labeled_message(&format!("{label} message"));
    let first = build::drawn(&format!("{label} randomizer"));
    let randomizer = build::search_randomizer(&param, &root, leaf, &message, &first, pattern);
    let signature = one_time.sign_for(&root, &message, &randomizer, &path);
    Input::new(&key, leaf, &message, &signature.to_bytes())
}

pub fn add(vectors: &mut Vectors) {
    let meant = || Meant::Fails(vec![Check::Codeword]);
    for (family, sums, leaves) in SUMS {
        for &sum in sums {
            for &leaf in leaves {
                let name = format!("sum_{sum:03}_{}", leaf_name(leaf));
                let input = built(&name, leaf, Pattern::sum(sum));
                vectors.add(Case::new(SUITE, family, &name, Kind::Built, meant(), input));
            }
        }
    }
}
