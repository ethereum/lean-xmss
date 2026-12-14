//! The `tampered` suite: 147 cases corrupting one part of a verifying input while holding `e` fixed.

use crate::build::{self, Pattern};
use crate::bytes::{labeled, labeled_message};
use crate::case::{Meant, Vectors};
use crate::explain::Check;
use crate::scheme::{self, CHAINS, HEIGHT, Key, LeafIndex, N, SecretKey};
use crate::suites::valid::Valid;
use crate::suites::{Base, ENDS, flip_end};

pub const SUITE: &str = "tampered";

const CHAINS_CHANGED: [usize; 12] = [0, 1, 3, 4, 39, 40, 63, 64, 75, 76, 78, 79];
const LEVELS_CHANGED: [usize; 7] = [1, 2, 15, 16, 17, 31, 32];

fn other_range(leaf: LeafIndex) -> (LeafIndex, LeafIndex) {
    match leaf.checked_add(1) {
        Some(next) => (leaf, next),
        None => (leaf - 1, leaf),
    }
}

pub fn add(vectors: &mut Vectors, valid: &Valid) {
    let root = || Meant::Fails(vec![Check::Root]);
    for base in valid.bases() {
        let leaf = base.signed.leaf;
        let mut add = |family: &str, name: String, meant: Meant, input| {
            let name = format!("{name}_{}", base.name());
            vectors.add(base.changed(SUITE, family, &name, meant, input));
        };

        for (end, last) in ENDS {
            let input = base.with_signature(|s| flip_end(&mut s.randomizer, last));
            add(
                "randomizer_bit",
                format!("randomizer_{end}"),
                Meant::Rejected,
                input,
            );
            let input = base.with_message(|message| flip_end(message, last));
            add(
                "message_bit",
                format!("message_{end}"),
                Meant::Rejected,
                input,
            );
            let input = base.with_key(|key| flip_end(&mut key[N..], last));
            add(
                "parameter_bit",
                format!("parameter_{end}"),
                Meant::Rejected,
                input,
            );
        }

        let signed = &base.signed;
        let next = scheme::be160_add(&signed.signature.randomizer, 1);
        let randomizer = build::search_randomizer(
            &signed.param(),
            &signed.root(),
            leaf,
            &signed.message,
            &next,
            Pattern::CODEWORD,
        );
        let input = base.with_signature(|s| s.randomizer = randomizer);
        add(
            "other_codeword",
            "other_codeword".to_string(),
            root(),
            input,
        );

        for chain in CHAINS_CHANGED {
            for (end, last) in ENDS {
                let input = base.with_signature(|s| flip_end(&mut s.values[chain], last));
                let name = format!("chain_{chain:02}_{end}");
                add("chain_value_bit", name, root(), input);
            }
        }

        for level in LEVELS_CHANGED {
            for (end, last) in ENDS {
                let input = base.with_signature(|s| flip_end(&mut s.path[level - 1], last));
                let name = format!("sibling_{level:02}_{end}");
                add("sibling_bit", name, root(), input);
            }
        }
        let input = base.with_signature(|s| s.path[HEIGHT - 1] = [0; N]);
        add(
            "sibling_bit",
            "last_sibling_zeros".to_string(),
            root(),
            input,
        );

        let other = other_key(base, "other seed", (leaf, leaf));
        add(
            "other_key",
            "other_seed".to_string(),
            Meant::Rejected,
            base.with_key(|key| *key = other),
        );
        let other = other_key(base, "key", other_range(leaf));
        add(
            "other_key",
            "other_range".to_string(),
            Meant::Rejected,
            base.with_key(|key| *key = other),
        );
        let message = labeled_message(&format!("tampered other message {}", base.name()));
        let input = base.with_message(|other| *other = message);
        add(
            "other_message",
            "other_message".to_string(),
            Meant::Rejected,
            input,
        );
    }
    const _: () = assert!(CHAINS == 80 && HEIGHT == 32);
}

fn other_key(base: &Base, what: &str, (first, last): (LeafIndex, LeafIndex)) -> Key {
    let seed = labeled(&format!("valid {} {what}", base.name()));
    SecretKey::over(&seed, first..=last).public_key()
}
