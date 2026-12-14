//! The `length` suite: 20 cases testing wrong signature, key, or message byte lengths.

use crate::case::{Input, Meant, Vectors};
use crate::explain::Check;
use crate::scheme::{N, SIGNATURE_SIZE};
use crate::suites::valid::Valid;

pub const SUITE: &str = "length";

const ZERO_END: &str = "last_sibling_zeros";
const BASE: &str = "leaf_00000000";
const ADDED: [usize; 5] = [1, N, 32, 256, SIGNATURE_SIZE];

pub fn add(vectors: &mut Vectors, valid: &Valid) {
    let size = || Meant::Fails(vec![Check::Size]);

    // Shorter signatures cut from a valid zero-ending signature (`2,259 B` and `2,240 B`).
    let base = valid.get(ZERO_END);
    let signature = base.signed.signature.to_bytes();
    assert_eq!(signature[SIGNATURE_SIZE - N..], [0; N]);
    for (name, kept) in [
        ("without_last_byte", SIGNATURE_SIZE - 1),
        ("without_last_sibling", SIGNATURE_SIZE - N),
    ] {
        let input = Input::new(
            &base.signed.key,
            base.signed.leaf,
            &base.signed.message,
            &signature[..kept],
        );
        vectors.add(base.changed(SUITE, "shorter", name, size(), input));
    }

    let base = valid.get(BASE);
    let (key, leaf, message) = (base.signed.key, base.signed.leaf, base.signed.message);
    let signature = base.signed.signature.to_bytes();

    // Longer signatures: +1, +20, +32, +256, +2260 bytes of 0x00 or 0xff, plus signature_twice (4,520 B).
    for added in ADDED {
        for (fill, byte) in [("zeros", 0x00), ("ones", 0xff)] {
            let name = format!("more_{added:04}_{fill}");
            let longer = [&signature[..], &vec![byte; added]].concat();
            let input = Input::new(&key, leaf, &message, &longer);
            vectors.add(base.changed(SUITE, "longer", &name, size(), input));
        }
    }
    let twice = [&signature[..], &signature].concat();
    let input = Input::new(&key, leaf, &message, &twice);
    vectors.add(base.changed(SUITE, "longer", "signature_twice", size(), input));

    // Wrong key or message lengths (32, 39, 41) and empty signature.
    let family = "key_or_message";
    let more = |bytes: &[u8]| [bytes, &[0]].concat();
    for (name, input) in [
        (
            "key_39_bytes",
            Input::new(&key[..39], leaf, &message, &signature),
        ),
        (
            "key_41_bytes",
            Input::new(&more(&key), leaf, &message, &signature),
        ),
        (
            "key_32_bytes",
            Input::new(&key[..32], leaf, &message, &signature),
        ),
        (
            "message_39_bytes",
            Input::new(&key, leaf, &message[..39], &signature),
        ),
        (
            "message_41_bytes",
            Input::new(&key, leaf, &more(&message), &signature),
        ),
        (
            "message_32_bytes",
            Input::new(&key, leaf, &message[..32], &signature),
        ),
        ("empty_signature", Input::new(&key, leaf, &message, &[])),
    ] {
        vectors.add(base.changed(SUITE, family, name, size(), input));
    }
}
