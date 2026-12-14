//! The `degenerate` suite: 2 cases (all-0x00 with `e = 0` and all-0xff with `e = 0xffffffff`).

use crate::case::{Case, Input, Kind, Meant, Vectors};
use crate::explain::Check;
use crate::scheme::{KEY_SIZE, LeafIndex, MESSAGE_SIZE, SIGNATURE_SIZE};

pub const SUITE: &str = "degenerate";

const CASES: [(&str, u8, LeafIndex); 2] = [("zeros", 0x00, 0), ("ones", 0xff, u32::MAX)];

pub fn add(vectors: &mut Vectors) {
    for (name, byte, leaf) in CASES {
        let input = Input::new(
            &[byte; KEY_SIZE],
            leaf,
            &[byte; MESSAGE_SIZE],
            &[byte; SIGNATURE_SIZE],
        );
        let meant = Meant::Fails(vec![Check::Codeword, Check::Root]);
        vectors.add(Case::new(
            SUITE,
            "same_byte",
            name,
            Kind::Built,
            meant,
            input,
        ));
    }
}
