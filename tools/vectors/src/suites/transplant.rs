//! The `transplant` suite: 58 cases moving valid scheme values to places where they do not belong.

use crate::case::{Case, Meant, Vectors};
use crate::explain::Check;
use crate::scheme::{self, LAST_POSITION};
use crate::suites::Base;
use crate::suites::valid::Valid;

pub const SUITE: &str = "transplant";

const CHAINS_SWAPPED: [(usize, usize); 3] = [(0, 1), (0, 79), (39, 40)];
const LEVELS_SWAPPED: [(usize, usize); 3] = [(1, 2), (16, 17), (31, 32)];
const PAIRS: [(&str, &str); 2] = [("range_00", "range_01"), ("top_split_0", "top_split_1")];
const MOVED: [&str; 4] = ["path", "chain_values", "randomizer", "index"];

/// Moves `path`, `chain_values`, `randomizer`, or explicit `leaf` between two signatures of one key.
pub fn two_signatures(suite: &str, a: &Base, b: &Base) -> Vec<Case> {
    assert_eq!(a.signed.key, b.signed.key, "two signatures of one key");
    let mut cases = Vec::new();
    for (into, from) in [(a, b), (b, a)] {
        let other = &from.signed.signature;
        for part in MOVED {
            let input = match part {
                "path" => into.with_signature(|s| s.path = other.path),
                "chain_values" => into.with_signature(|s| s.values = other.values),
                "randomizer" => into.with_signature(|s| s.randomizer = other.randomizer),
                _ => into.with_leaf(|leaf| *leaf = from.signed.leaf),
            };
            let meant = match part {
                "path" | "chain_values" => Meant::Fails(vec![Check::Root]),
                _ => Meant::Rejected,
            };
            let name = format!("{part}_of_{}_in_{}", from.name(), into.name());
            cases.push(into.changed(suite, "two_signatures", &name, meant, input));
        }
    }
    cases
}

pub fn add(vectors: &mut Vectors, valid: &Valid) {
    let root = || Meant::Fails(vec![Check::Root]);
    for base in valid.bases() {
        let signed = &base.signed;
        let (param, leaf) = (signed.param(), signed.leaf);
        let digits = signed.trace().digits;
        let chain_at = |digit: usize| {
            digits
                .iter()
                .position(|&d| usize::from(d) == digit)
                .unwrap_or_else(|| panic!("{} has no chain at digit {digit}", base.name()))
        };
        let walked = |chain: usize, to: usize| {
            let from = usize::from(digits[chain]);
            scheme::chain(
                &param,
                leaf,
                chain,
                from,
                to,
                signed.signature.values[chain],
            )
        };

        for digit in 0..LAST_POSITION {
            let chain = chain_at(digit);
            let value = walked(chain, digit + 1);
            let name = format!("next_step_digit_{digit}_{}", base.name());
            let input = base.with_signature(|s| s.values[chain] = value);
            vectors.add(base.changed(SUITE, "walked_chain", &name, root(), input));
        }
        for digit in 0..LAST_POSITION - 1 {
            let chain = chain_at(digit);
            let value = walked(chain, LAST_POSITION);
            let name = format!("end_digit_{digit}_{}", base.name());
            let input = base.with_signature(|s| s.values[chain] = value);
            vectors.add(base.changed(SUITE, "walked_chain", &name, root(), input));
        }

        for (a, b) in CHAINS_SWAPPED {
            let name = format!("chains_{a:02}_{b:02}_{}", base.name());
            let input = base.with_signature(|s| s.values.swap(a, b));
            vectors.add(base.changed(SUITE, "swapped_chain_values", &name, root(), input));
        }
        for (a, b) in LEVELS_SWAPPED {
            let name = format!("siblings_{a:02}_{b:02}_{}", base.name());
            let input = base.with_signature(|s| s.path.swap(a - 1, b - 1));
            vectors.add(base.changed(SUITE, "swapped_siblings", &name, root(), input));
        }
    }

    for leaf in super::valid::BASE_LEAVES {
        let base = valid.get(&format!("from_starts_{}", super::valid::leaf_name(leaf)));
        let one_time = valid.one_time(base.name());
        let digits = base.signed.trace().digits;
        for digit in 1..=LAST_POSITION {
            let chain = digits
                .iter()
                .position(|&d| usize::from(d) == digit)
                .unwrap_or_else(|| panic!("no chain at digit {digit}"));
            let value = one_time.value(chain, digit - 1);
            let name = format!("step_before_digit_{digit}_{}", base.name());
            let input = base.with_signature(|s| s.values[chain] = value);
            vectors.add(base.changed(SUITE, "walked_chain", &name, root(), input));
        }
    }

    for (a, b) in PAIRS {
        for case in two_signatures(SUITE, valid.get(a), valid.get(b)) {
            vectors.add(case);
        }
    }
}
