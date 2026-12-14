//! The `leaf_index` suite: 97 cases changing only the explicit uint32 `leaf_index`.

use crate::case::{Meant, Vectors};
use crate::scheme::HEIGHT;
use crate::suites::valid::Valid;

pub const SUITE: &str = "leaf_index";

const REVERSED: &str = "leaf_01020304";

pub fn add(vectors: &mut Vectors, valid: &Valid) {
    for base in valid.bases() {
        for bit in 0..HEIGHT {
            let name = format!("bit_{bit:02}_{}", base.name());
            let input = base.with_leaf(|leaf| *leaf ^= 1 << bit);
            vectors.add(base.changed(SUITE, "changed_bit", &name, Meant::Rejected, input));
        }
    }

    let base = valid.get(REVERSED);
    let name = format!("reversed_{}", base.name());
    let input = base.with_leaf(|leaf| *leaf = leaf.swap_bytes());
    vectors.add(base.changed(SUITE, "reversed_bytes", &name, Meant::Rejected, input));
}
