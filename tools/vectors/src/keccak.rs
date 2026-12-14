//! Pure-Rust Keccak-f[1600], Keccak-256 (`0x01`), SHAKE256 (`0x1f`), and 4-way batched hashing.
//!
//! Zero external dependencies. Matches `formal/Scheme/Keccak.lean`, `formal/Scheme/Shake.lean`,
//! and `evm/xmss.py`.

/// Rate in bytes of Keccak-256 and SHAKE256 (`1600 - 2 * 256 = 1088` bits = `136` bytes).
pub const RATE: usize = 136;
/// Rate in 64-bit lanes (`136 / 8 = 17`).
pub const RATE_LANES: usize = RATE / 8;
/// Output length of Keccak-256 in bytes.
pub const OUT_LEN: usize = 32;

const KECCAK_SUFFIX: u8 = 0x01;
const SHAKE_SUFFIX: u8 = 0x1f;

/// The 24 Keccak-f[1600] round constants (iota).
const RC: [u64; 24] = [
    0x0000_0000_0000_0001,
    0x0000_0000_0000_8082,
    0x8000_0000_0000_808a,
    0x8000_0000_8000_8000,
    0x0000_0000_0000_808b,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8009,
    0x0000_0000_0000_008a,
    0x0000_0000_0000_0088,
    0x0000_0000_8000_8009,
    0x0000_0000_8000_000a,
    0x0000_0000_8000_808b,
    0x8000_0000_0000_008b,
    0x8000_0000_0000_8089,
    0x8000_0000_0000_8003,
    0x8000_0000_0000_8002,
    0x8000_0000_0000_0080,
    0x0000_0000_0000_800a,
    0x8000_0000_8000_000a,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8080,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8008,
];

/// Destination lane and left-rotation amount for each of the 24 rho/pi steps starting at lane 1.
const RHO_PI: [(usize, u32); 24] = [
    (10, 1),
    (7, 3),
    (11, 6),
    (17, 10),
    (18, 15),
    (3, 21),
    (5, 28),
    (16, 36),
    (8, 45),
    (21, 55),
    (24, 2),
    (4, 14),
    (15, 27),
    (23, 41),
    (19, 56),
    (13, 8),
    (12, 25),
    (2, 43),
    (20, 62),
    (14, 18),
    (22, 39),
    (9, 61),
    (6, 20),
    (1, 44),
];

/// Scalar Keccak-f[1600] permutation on 25 little-endian 64-bit lanes.
#[inline]
pub fn keccak_f(s: &mut [u64; 25]) {
    for &rc in &RC {
        // Theta
        let mut c = [0u64; 5];
        for x in 0..5 {
            c[x] = s[x] ^ s[x + 5] ^ s[x + 10] ^ s[x + 15] ^ s[x + 20];
        }
        for x in 0..5 {
            let d = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
            s[x] ^= d;
            s[x + 5] ^= d;
            s[x + 10] ^= d;
            s[x + 15] ^= d;
            s[x + 20] ^= d;
        }

        // Rho and Pi
        let mut lane = s[1];
        for &(to, rot) in &RHO_PI {
            let next = s[to];
            s[to] = lane.rotate_left(rot);
            lane = next;
        }

        // Chi
        for y in (0..25).step_by(5) {
            let t0 = s[y];
            let t1 = s[y + 1];
            let t2 = s[y + 2];
            let t3 = s[y + 3];
            let t4 = s[y + 4];
            s[y] = t0 ^ ((!t1) & t2);
            s[y + 1] = t1 ^ ((!t2) & t3);
            s[y + 2] = t2 ^ ((!t3) & t4);
            s[y + 3] = t3 ^ ((!t4) & t0);
            s[y + 4] = t4 ^ ((!t0) & t1);
        }

        // Iota
        s[0] ^= rc;
    }
}

/// Absorbs `parts` into a fresh sponge state with domain/padding suffix `suffix`, then squeezes
/// `out.len()` bytes.
fn sponge(parts: &[&[u8]], suffix: u8, out: &mut [u8]) {
    let mut state = [0u64; 25];
    let mut block = [0u8; RATE];
    let mut pos = 0usize;

    for part in parts {
        let mut slice = *part;
        while !slice.is_empty() {
            let take = (RATE - pos).min(slice.len());
            block[pos..pos + take].copy_from_slice(&slice[..take]);
            pos += take;
            slice = &slice[take..];
            if pos == RATE {
                absorb_block(&mut state, &block);
                pos = 0;
            }
        }
    }

    // Pad with `suffix || 0x00* || 0x80` to complete the final 136-byte block.
    block[pos..].fill(0);
    block[pos] = suffix;
    block[RATE - 1] |= 0x80;
    absorb_block(&mut state, &block);

    // Squeeze `out.len()` bytes.
    let mut offset = 0usize;
    while offset < out.len() {
        let take = (out.len() - offset).min(RATE);
        squeeze_block(&state, &mut out[offset..offset + take]);
        offset += take;
        if offset < out.len() {
            keccak_f(&mut state);
        }
    }
}

#[inline]
fn absorb_block(state: &mut [u64; 25], block: &[u8; RATE]) {
    for i in 0..RATE_LANES {
        let word = u64::from_le_bytes(block[8 * i..8 * i + 8].try_into().unwrap());
        state[i] ^= word;
    }
    keccak_f(state);
}

#[inline]
fn squeeze_block(state: &[u64; 25], out: &mut [u8]) {
    let full_words = out.len() / 8;
    for i in 0..full_words {
        out[8 * i..8 * i + 8].copy_from_slice(&state[i].to_le_bytes());
    }
    let rem = out.len() % 8;
    if rem != 0 {
        let tail = state[full_words].to_le_bytes();
        out[8 * full_words..].copy_from_slice(&tail[..rem]);
    }
}

/// Keccak-256 of a single byte slice.
pub fn keccak256(data: &[u8]) -> [u8; OUT_LEN] {
    keccak256_parts(&[data])
}

/// Keccak-256 of concatenated byte slices without heap allocation.
pub fn keccak256_parts(parts: &[&[u8]]) -> [u8; OUT_LEN] {
    let mut out = [0u8; OUT_LEN];
    sponge(parts, KECCAK_SUFFIX, &mut out);
    out
}

/// SHAKE256 of concatenated byte slices into `out`.
pub fn shake256(parts: &[&[u8]], out: &mut [u8]) {
    sponge(parts, SHAKE_SUFFIX, out);
}

/// 4-way lane-parallel Keccak-f[1600] over four independent states.
///
/// Storing each of the 25 lanes as `[u64; 4]` lets LLVM emit 256-bit SIMD instructions on
/// targets that support them while remaining portable safe Rust.
#[inline]
pub fn keccak_f_x4(s: &mut [[u64; 4]; 25]) {
    for &rc in &RC {
        let mut c = [[0u64; 4]; 5];
        for x in 0..5 {
            for lane in 0..4 {
                c[x][lane] = s[x][lane]
                    ^ s[x + 5][lane]
                    ^ s[x + 10][lane]
                    ^ s[x + 15][lane]
                    ^ s[x + 20][lane];
            }
        }
        for x in 0..5 {
            let prev = c[(x + 4) % 5];
            let next = c[(x + 1) % 5];
            let d = [
                prev[0] ^ next[0].rotate_left(1),
                prev[1] ^ next[1].rotate_left(1),
                prev[2] ^ next[2].rotate_left(1),
                prev[3] ^ next[3].rotate_left(1),
            ];
            for row in [0, 5, 10, 15, 20] {
                for lane in 0..4 {
                    s[x + row][lane] ^= d[lane];
                }
            }
        }

        let mut cur = s[1];
        for &(to, rot) in &RHO_PI {
            let next = s[to];
            s[to] = [
                cur[0].rotate_left(rot),
                cur[1].rotate_left(rot),
                cur[2].rotate_left(rot),
                cur[3].rotate_left(rot),
            ];
            cur = next;
        }

        for y in (0..25).step_by(5) {
            let t0 = s[y];
            let t1 = s[y + 1];
            let t2 = s[y + 2];
            let t3 = s[y + 3];
            let t4 = s[y + 4];
            for lane in 0..4 {
                s[y][lane] = t0[lane] ^ ((!t1[lane]) & t2[lane]);
                s[y + 1][lane] = t1[lane] ^ ((!t2[lane]) & t3[lane]);
                s[y + 2][lane] = t2[lane] ^ ((!t3[lane]) & t4[lane]);
                s[y + 3][lane] = t3[lane] ^ ((!t4[lane]) & t0[lane]);
                s[y + 4][lane] = t4[lane] ^ ((!t0[lane]) & t1[lane]);
            }
        }

        for lane in &mut s[0] {
            *lane ^= rc;
        }
    }
}

/// Packs a single padded Keccak-256 block (`data.len() < RATE`) into 17 little-endian 64-bit
/// words.
#[inline]
pub fn pack_single_block(data: &[u8]) -> [u64; RATE_LANES] {
    assert!(data.len() < RATE, "single block requires len < {RATE}");
    let mut block = [0u8; RATE];
    block[..data.len()].copy_from_slice(data);
    block[data.len()] = KECCAK_SUFFIX;
    block[RATE - 1] |= 0x80;
    let mut words = [0u64; RATE_LANES];
    for i in 0..RATE_LANES {
        words[i] = u64::from_le_bytes(block[8 * i..8 * i + 8].try_into().unwrap());
    }
    words
}

/// Computes Keccak-256 for `count` equal-length inputs (`LEN < RATE`) using 4-way batching,
/// writing the first `OUT` bytes (`OUT <= 32`) of each digest into `out`.
pub fn hash_many_short<const LEN: usize, const OUT: usize>(
    inputs: &[[u8; LEN]],
    out: &mut [[u8; OUT]],
) {
    assert!(LEN < RATE && OUT <= OUT_LEN);
    assert_eq!(inputs.len(), out.len());

    let mut i = 0usize;
    while i + 4 <= inputs.len() {
        let w0 = pack_single_block(&inputs[i]);
        let w1 = pack_single_block(&inputs[i + 1]);
        let w2 = pack_single_block(&inputs[i + 2]);
        let w3 = pack_single_block(&inputs[i + 3]);

        let mut state = [[0u64; 4]; 25];
        for lane in 0..RATE_LANES {
            state[lane] = [w0[lane], w1[lane], w2[lane], w3[lane]];
        }
        keccak_f_x4(&mut state);

        for lane in 0..4 {
            let mut full = [0u8; OUT_LEN];
            for w in 0..4 {
                full[8 * w..8 * w + 8].copy_from_slice(&state[w][lane].to_le_bytes());
            }
            out[i + lane].copy_from_slice(&full[..OUT]);
        }
        i += 4;
    }

    while i < inputs.len() {
        let digest = keccak256(&inputs[i]);
        out[i].copy_from_slice(&digest[..OUT]);
        i += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bytes::hex;

    fn ramp(len: usize) -> Vec<u8> {
        (0..len).map(|i| (i & 0xff) as u8).collect()
    }

    /// Pins every Keccak-256 known answer from `formal/Tests/Vectors.lean` (Ethereum & OpenSSL).
    #[test]
    fn keccak256_matches_formal_known_answers() {
        assert_eq!(
            hex(&keccak256(b"")),
            "0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"
        );
        assert_eq!(
            hex(&keccak256(b"abc")),
            "0x4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45"
        );
        for (len, expected) in [
            (
                0,
                "0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470",
            ),
            (
                84,
                "0x4a40f287c7b21ed8e07bda2c39a927cb3c489a4a3b2ecb38b5fad1b114c9b082",
            ),
            (
                135,
                "0xcbdfd9dee5faad3818d6b06f95a219fd290b0e1706f6a82e5a595b9ce9faca62",
            ),
            (
                136,
                "0x7ce759f1ab7f9ce437719970c26b0a66ff11fe3e38e17df89cf5d29c7d7f807e",
            ),
            (
                137,
                "0xac73d4fae68b8453f764007c1a20ce95994187861f0c3227a3a8e99a73a3b1db",
            ),
            (
                272,
                "0xfdf2ec49e749960d3c8521a0219af8d03e30e2b3bf19bd16150ee0eaf133d66e",
            ),
            (
                300,
                "0xa679e749a6af300c36e7ff2255d220864eab27b382f9cfdc5aa4d13563ba36ff",
            ),
        ] {
            let input = ramp(len);
            assert_eq!(hex(&keccak256(&input)), expected, "len {len}");
            // Split across arbitrary chunks to test streaming absorption.
            let split = len / 3;
            assert_eq!(
                keccak256_parts(&[&input[..split], &input[split..]]),
                keccak256(&input),
                "split len {len}"
            );
        }
    }

    /// Pins every SHAKE256 known answer from `formal/Tests/Vectors.lean`, including multi-block
    /// inputs and squeezes up to 1,600 bytes (12 blocks).
    #[test]
    fn shake256_matches_formal_known_answers() {
        let mut out = [0u8; 126];
        shake256(&[b""], &mut out);
        assert_eq!(
            hex(&out),
            concat!(
                "0x",
                "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762fd75dc4ddd8c0f200cb05019d67b592f6",
                "fc821c49479ab48640292eacb3b7c4be141e96616fb13957692cc7edd0b45ae3dc07223c8e92937bef84bc0eab862853",
                "349ec75546f58fb7c2775c38462c5010d846c185c15111e595522a6bcd16"
            )
        );
        shake256(&[b"abc"], &mut out);
        assert_eq!(
            hex(&out),
            concat!(
                "0x",
                "483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739d5a15bef186a5386c75744c0527e1faa",
                "9f8726e462a12a4feb06bd8801e751e41385141204f329979fd3047a13c5657724ada64d2470157b3cdc288620944d78",
                "dbcddbd912993f0913f164fb2ce95131a2d09a3e6d51cbfc622720d7a75c"
            )
        );
        // SHAKE256 is distinct from Keccak-256 on the first 32 bytes.
        assert_ne!(&out[..32], &keccak256(b"abc")[..]);

        for (len, expected) in [
            (
                74,
                concat!(
                    "0x",
                    "611b9e9cd1ba6dfca3119bab36a2eb5cdb1f41b3088e432d783b72bec02da47c8951f9dbe7c93d5b2180e74bb7d1366f",
                    "d5767e0cbbff17f98c7fc501bbf39a55117bff2a34350b5d345f36c683ba2c96057d38d0f13dbd433a08c6f5ee2ffb8c",
                    "c471d51da296701fcfcff6798158ee9c51717c1563b29c7a1bfe59be7f39"
                ),
            ),
            (
                135,
                concat!(
                    "0x",
                    "c45dae624ad8a2f5aa7bac9d7557737fd91c96eedb70a6be5574d57a844eade07f4056bf081a1098101cea8132188c42",
                    "2136feb4687d1e2209f3fd28bedfb8f4468cba8501763511f507c9c14537403bf7804a89607b4c3f5afd484ec0c411c6",
                    "1e61d8784b2a0cb281ef9f44a4e32732adaba131875b0e34d587d1e63fea"
                ),
            ),
            (
                136,
                concat!(
                    "0x",
                    "b7ff4073b3f5a8eabd6e17705ca7f6761a31058f9df781a6a47e3a3063b9d67a757e8dbf043dac48d2154e46d59c0b9e",
                    "8bc36ba035153691fbe83b9eff5dae4a0aa01d73c984c49adc271297af1baa96931f24ef47a11781fed7722a293e2236",
                    "47e4be704fd5d63ee4e15a4a7cf7ad586b561b840e6225e6aae344dbe9a1"
                ),
            ),
            (
                137,
                concat!(
                    "0x",
                    "01d90952c642a5eb2a8fc9d713f843a45d7ac05132dddcb2efc9bebc27e37bcbe42130c36f3540250ab11796980e7736",
                    "83f28d07f0f838606fb9c45e452bd38fb9ed42c8994cbad998a1971cf3d7bc763f40cb04fefe876a20c27ece851d4895",
                    "39e1eaa5ecd62bb20bdad6526819462c6e4efb71a45c5b46dd012647abd1"
                ),
            ),
            (
                272,
                concat!(
                    "0x",
                    "8379a36d10791291fbc946794bf8009519fd0b2ff6c0bd99a2b014e8422abef08de0d667db69fa4203fd37232cbb5c79",
                    "80a795ea6795025551995d904cb24eabf077f63edad33b4af0316145cd7d65099eb127f921f19b9a197cc7508eea5c1a",
                    "e3cf5dd77924b581784f4ac6c528a6bafa9982809844d64829bfbaf82d19"
                ),
            ),
            (
                300,
                concat!(
                    "0x",
                    "bced6f4208dce0e6bc155ae057d0589bbfa798b46c7866d107e8d14aee3a46e9a292d82d60f77802cadfa9a46c8142a7",
                    "268863fbb6f64007d6e9fd44334f0ece99b18c33f33ccf7b0df916e4889508473aa6f226734cd80ae0e180985884d57e",
                    "990ad16b511020ed5049b23d8150043eb4a902299e0498bf33484fb8de22"
                ),
            ),
        ] {
            let input = ramp(len);
            shake256(&[&input], &mut out);
            assert_eq!(hex(&out), expected, "shake126 len {len}");
        }

        // Long multi-block squeeze: 1,600 bytes (12 blocks) on the 74-byte ramp.
        let r74 = ramp(74);
        let mut out1600 = [0u8; 1600];
        shake256(&[&r74[..20], &r74[20..42], &r74[42..]], &mut out1600);
        assert_eq!(
            hex(&out1600[..52]),
            "0x611b9e9cd1ba6dfca3119bab36a2eb5cdb1f41b3088e432d783b72bec02da47c8951f9dbe7c93d5b2180e74bb7d1366fd5767e0c"
        );
        for (offset, expected) in [
            (
                0,
                "0x611b9e9cd1ba6dfca3119bab36a2eb5cdb1f41b3088e432d783b72bec02da47c8951f9dbe7c93d5b",
            ),
            (126, "0x83f5377100cce533680d89cdb6e119c7a6215260"),
            (130, "0x00cce533680d89cdb6e119c7a621526030659022"),
            (1496, "0xe1e447a9507a0a581c1faa8c591aaaca89672e5d"),
            (1580, "0x5aa5b1babc8e479a092083fbe6149f8e86cec66c"),
        ] {
            let len = (expected.len() - 2) / 2;
            assert_eq!(
                hex(&out1600[offset..offset + len]),
                expected,
                "window {offset}"
            );
        }

        // Multi-block squeeze boundary: empty input to 137 bytes.
        let mut out137 = [0u8; 137];
        shake256(&[b""], &mut out137);
        assert_eq!(hex(&out137[126..]), "0xcf86f3d122109e3b1fdd94");
    }

    /// Differential test: production `hash_many_short` (4-way `keccak_f_x4` + leftover scalar
    /// lanes) matches scalar `keccak256` across empty, partial batches, exact multiples, and
    /// short-block boundary lengths (`0`, `1`, `62`, `124`, `135`).
    #[test]
    fn x4_matches_scalar_across_batch_sizes_and_lengths() {
        fn check_len<const LEN: usize, const OUT: usize>(counts: &[usize]) {
            for &count in counts {
                let mut inputs = Vec::with_capacity(count);
                for i in 0..count {
                    let mut item = [0u8; LEN];
                    for (j, byte) in item.iter_mut().enumerate() {
                        *byte = ((i * 37 + j * 13 + 7) & 0xff) as u8;
                    }
                    inputs.push(item);
                }
                let mut out = vec![[0u8; OUT]; count];
                hash_many_short::<LEN, OUT>(&inputs, &mut out);
                for (i, item) in inputs.iter().enumerate() {
                    assert_eq!(
                        &out[i][..],
                        &keccak256(item)[..OUT],
                        "LEN {LEN} OUT {OUT} count {count} i {i}"
                    );
                }
            }
        }

        let counts = &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 63, 64, 65, 73];
        check_len::<0, 32>(&[0, 1, 4, 7]);
        check_len::<1, 32>(&[0, 1, 4, 7]);
        check_len::<62, 20>(counts);
        check_len::<124, 20>(counts);
        check_len::<124, 32>(&[0, 1, 3, 4, 5, 9]);
        check_len::<135, 32>(&[0, 1, 3, 4, 5, 7]);
    }
}
