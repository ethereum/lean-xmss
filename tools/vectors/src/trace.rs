//! Verification traces (`vectors/trace/*.json`): intermediate digests, digits, chain ends,
//! leaf hash, Merkle nodes, and 6 sampled hash preimages/outputs (`digest`, nonzero `chainStep`,
//! `leaf`, and `node` at levels 1, 17, and 32).

use crate::case::Case;
use crate::json::Json;
use crate::scheme::{self, CHAINS, Digest, HEIGHT, LAST_POSITION, inputs};
use crate::suites::Signed;

/// The levels whose node preimage is recorded: leaf parent, mid-tree, and root.
pub const LEVELS: [usize; 3] = [1, 17, 32];

fn hexes(values: &[Digest]) -> Json {
    Json::Array(values.iter().map(|value| Json::hex(value)).collect())
}

fn hashed(kind: &str, at: &[(&str, u64)], input: &[u8], output: &Digest) -> Json {
    assert_eq!(
        scheme::th_of(input),
        *output,
        "the hash of the input of {kind}"
    );
    let mut fields = vec![("hash".to_string(), Json::string(kind))];
    fields.extend(
        at.iter()
            .map(|(name, value)| (name.to_string(), Json::Number(*value))),
    );
    fields.push(("input".to_string(), Json::hex(input)));
    fields.push(("output".to_string(), Json::hex(output)));
    Json::Object(fields)
}

/// The relative path and JSON text of the trace of a verifying case.
pub fn file(case: &Case) -> (String, String) {
    let signed = Signed::of(&case.input);
    let (param, root, leaf, trace) = (signed.param(), signed.root(), signed.leaf, signed.trace());
    let signature = &signed.signature;
    assert!(
        trace.codeword() && trace.reached() == root,
        "a trace is of a case that verifies"
    );

    // Pick a step of the last chain with a step from a nonzero position so neither chain index
    // nor position in ADRS is zero.
    let chain = (1..CHAINS)
        .rev()
        .find(|&chain| usize::from(trace.digits[chain]) < LAST_POSITION)
        .expect("a chain with a step");
    let digit = usize::from(trace.digits[chain]);
    let from = digit.max(1);
    let before = scheme::chain(&param, leaf, chain, digit, from, signature.values[chain]);
    let after = scheme::chain(&param, leaf, chain, from, from + 1, before);

    let mut hashes = vec![
        hashed(
            "digest",
            &[],
            &inputs::digest(&signature.randomizer, &param, &root, leaf, &signed.message),
            &trace.digest,
        ),
        hashed(
            "chainStep",
            &[("chain", chain as u64), ("from", from as u64)],
            &inputs::chain_step(&param, leaf, chain, from, &before),
            &after,
        ),
        hashed(
            "leaf",
            &[],
            &inputs::leaf(&param, leaf, &trace.ends),
            &trace.leaf,
        ),
    ];
    for level in LEVELS {
        let below = match level {
            1 => trace.leaf,
            level => trace.nodes[level - 2],
        };
        let sibling = signature.path[level - 1];
        let children = match (leaf >> (level - 1)) & 1 {
            0 => [below, sibling],
            _ => [sibling, below],
        };
        let index = (u64::from(leaf) >> level) as u32;
        hashes.push(hashed(
            "node",
            &[("level", level as u64), ("index", index.into())],
            &inputs::node(&param, level, index, &children),
            &trace.nodes[level - 1],
        ));
    }
    const _: () = assert!(LEVELS[2] == HEIGHT);

    let digits = trace.digits.iter().map(|&digit| Json::Number(digit.into()));
    let json = Json::object([
        ("case", Json::string(&case.path)),
        ("leafIndex", Json::Number(leaf.into())),
        ("parameter", Json::hex(&param)),
        ("root", Json::hex(&root)),
        ("digest", Json::hex(&trace.digest)),
        ("digits", Json::Array(digits.collect())),
        ("digitSum", Json::Number(trace.sum as u64)),
        ("chainEnds", hexes(&trace.ends)),
        ("leaf", Json::hex(&trace.leaf)),
        ("nodes", hexes(&trace.nodes)),
        ("hashes", Json::Array(hashes)),
    ]);
    let name = case.path.rsplit('/').next().unwrap();
    (format!("trace/{name}.json"), json.to_text())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bytes::hex;
    use crate::suites::tests::shared;

    fn bytes(json: &Json, name: &str) -> Vec<u8> {
        json.get(name).and_then(Json::as_bytes).unwrap()
    }

    fn list<'a>(json: &'a Json, name: &str) -> &'a [Json] {
        json.get(name).and_then(Json::as_array).unwrap()
    }

    fn number(json: &Json, name: &str) -> usize {
        match json.get(name) {
            Some(Json::Number(value)) => *value as usize,
            other => panic!("{name} is {other:?}"),
        }
    }

    #[test]
    fn a_trace_has_what_a_verification_computes() {
        for (name, path, leaf) in [
            ("leaf_00000000", "verify/valid/leaf_00000000", 0u32),
            ("leaf_ffffffff", "verify/valid/leaf_ffffffff", 0xffff_ffff),
            ("verify_valid", "verify/known_answer/verify_valid", 612),
        ] {
            let text = shared().file(&format!("trace/{name}.json")).unwrap();
            let json = Json::parse(std::str::from_utf8(text).unwrap()).unwrap();
            let case = shared().cases().iter().find(|case| case.path == path);
            let signed = Signed::of(&case.unwrap().input);
            let trace = signed.trace();

            assert_eq!(json.get("case"), Some(&Json::string(path)));
            assert_eq!(json.get("leafIndex"), Some(&Json::Number(leaf.into())));
            assert_eq!(signed.leaf, leaf);
            assert_eq!(bytes(&json, "root"), signed.key[..scheme::N]);
            assert_eq!(bytes(&json, "parameter"), signed.key[scheme::N..]);
            assert_eq!(bytes(&json, "digest"), trace.digest);
            assert_eq!(json.get("digitSum"), Some(&Json::Number(160)));
            let digits: Vec<Json> = trace
                .digits
                .iter()
                .map(|&d| Json::Number(d.into()))
                .collect();
            assert_eq!(list(&json, "digits"), digits);
            let ends = list(&json, "chainEnds");
            assert_eq!(ends.len(), 80);
            assert!(
                ends.iter()
                    .zip(trace.ends)
                    .all(|(end, value)| *end == Json::hex(&value))
            );
            assert_eq!(bytes(&json, "leaf"), trace.leaf);
            let nodes = list(&json, "nodes");
            assert_eq!(nodes.len(), 32);
            assert!(
                nodes
                    .iter()
                    .zip(trace.nodes)
                    .all(|(node, value)| *node == Json::hex(&value))
            );
            assert_eq!(nodes[31], Json::hex(&signed.key[..scheme::N]));

            let hashes = list(&json, "hashes");
            let kinds: Vec<_> = hashes
                .iter()
                .map(|hash| hash.get("hash").unwrap().as_str().unwrap())
                .collect();
            assert_eq!(
                kinds,
                ["digest", "chainStep", "leaf", "node", "node", "node"]
            );
            let sizes: Vec<_> = hashes
                .iter()
                .map(|hash| bytes(hash, "input").len())
                .collect();
            assert_eq!(sizes, [124, 62, 1642, 82, 82, 82]);
            for (i, hash) in hashes.iter().enumerate() {
                let input = bytes(hash, "input");
                assert_eq!(bytes(hash, "output"), scheme::hash(&input)[..scheme::N]);
                if i == 0 {
                    assert_eq!(input[..20], signed.signature.randomizer);
                    assert_eq!(input[20..40], signed.key[scheme::N..]);
                    assert_eq!(input[40..60], signed.key[..scheme::N]);
                    assert_eq!(input[120..124], leaf.to_be_bytes());
                } else {
                    assert_eq!(input[..scheme::N], signed.key[scheme::N..]);
                }
            }

            let (chain, from) = (number(&hashes[1], "chain"), number(&hashes[1], "from"));
            assert!(chain != 0 && from != 0 && from < 3);
            assert!(usize::from(trace.digits[chain]) <= from);
            let after: Digest = bytes(&hashes[1], "output").try_into().unwrap();
            let end = scheme::chain(&signed.param(), leaf, chain, from + 1, 3, after);
            assert_eq!(end, trace.ends[chain]);

            for (hash, level) in hashes[3..].iter().zip([1, 17, 32]) {
                assert_eq!(number(hash, "level"), level);
                assert_eq!(number(hash, "index") as u64, u64::from(leaf) >> level);
                assert_eq!(bytes(hash, "output"), trace.nodes[level - 1]);
                let input = bytes(hash, "input");
                let below = if level == 1 {
                    trace.leaf
                } else {
                    trace.nodes[level - 2]
                };
                let sibling = signed.signature.path[level - 1];
                let children = match (leaf >> (level - 1)) & 1 {
                    0 => [below, sibling],
                    _ => [sibling, below],
                };
                assert_eq!(hex(&input[42..]), hex(children.as_flattened()));
            }
        }
    }

    #[test]
    fn the_chain_step_never_leaves_position_0() {
        let mut at_digit_0 = 0;
        for case in shared().cases().iter().filter(|case| case.suite == "valid") {
            let json = Json::parse(&file(case).1).unwrap();
            let step = &list(&json, "hashes")[1];
            let (chain, from) = (number(step, "chain"), number(step, "from"));
            assert!(chain != 0 && (1..3).contains(&from), "{}", case.path);
            let digit = usize::from(Signed::of(&case.input).trace().digits[chain]);
            assert!(digit <= from, "{}", case.path);
            at_digit_0 += usize::from(digit == 0);
        }
        assert!(at_digit_0 > 0);
    }

    #[test]
    #[should_panic(expected = "a trace is of a case that verifies")]
    fn a_rejected_case_has_no_trace() {
        let case = shared()
            .cases()
            .iter()
            .find(|case| case.suite == "tampered")
            .unwrap();
        file(case);
    }
}
