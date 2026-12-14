// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

/// @title LeanXmssReference
/// @notice Plain loop-based Solidity reference verifier for leanXMSS, written with zero assembly
///         to mirror `formal/Scheme/Spec.lean` line by line.
/// @dev Parameters: `n = 20`, `h = 32`, `w = 4`, `v = 80`, `T = 160`.
///      Public key: `root (20) || P (20)` = 40 bytes.
///      Leaf index: explicit `uint32 leafIndex`.
///      Message: 40 bytes.
///      Signature: `R (20) || y_0..y_79 (1600) || pi_0..pi_31 (640)` = 2,260 bytes.
library LeanXmssReference {
    /// `n`: hash value length in bytes.
    uint256 internal constant N = 20;
    /// `v`: number of WOTS+C chains (positions 0..3).
    uint256 internal constant CHAINS = 80;
    /// `T`: target sum of codeword digits.
    uint256 internal constant TARGET_SUM = 160;
    /// `h`: Merkle tree height.
    uint256 internal constant HEIGHT = 32;
    uint256 internal constant KEY_LENGTH = 40;
    uint256 internal constant MESSAGE_LENGTH = 40;
    uint256 internal constant SIGNATURE_LENGTH = 2260;

    /// FIPS 205 compressed address types: chain step, one-time public key, tree node.
    uint8 internal constant ADRS_CHAIN = 0;
    uint8 internal constant ADRS_WOTS_PK = 1;
    uint8 internal constant ADRS_TREE = 2;

    /// `BE_8(0) || BE_8(18) || ctx` where `ctx` is `leanXMSS:h32w4T160`.
    bytes20 internal constant FRAME = hex"00126c65616e584d53533a683332773454313630";

    /// @notice Verifies `signature` for `message` at explicit `leafIndex` under `publicKey`.
    function verify(
        bytes calldata publicKey,
        uint32 leafIndex,
        bytes calldata message,
        bytes calldata signature
    ) internal pure returns (bool) {
        if (publicKey.length != KEY_LENGTH) return false;
        if (message.length != MESSAGE_LENGTH) return false;
        if (signature.length != SIGNATURE_LENGTH) return false;
        (bool codeword, bytes20 reached) = root(publicKey, leafIndex, message, signature);
        return codeword && reached == bytes20(publicKey[0:20]);
    }

    /// @notice Computes the root reached by `signature` and whether its digest is a codeword.
    /// @dev Continues past off-sum digests so callers can classify `codeword` and `root` independently.
    ///      Reads `publicKey[0:40]`, `message[0:40]`, and `signature[0:2260]`, reverting if any is shorter.
    function root(
        bytes calldata publicKey,
        uint32 leafIndex,
        bytes calldata message,
        bytes calldata signature
    ) internal pure returns (bool codeword, bytes20 reached) {
        bytes20 pkRoot = bytes20(publicKey[0:20]);
        bytes20 parameter = bytes20(publicKey[20:40]);
        bytes20 leaf;
        (codeword, leaf) = otsLeaf(
            parameter, pkRoot, leafIndex, message[0:40], bytes20(signature[0:20]), signature[20:1620]
        );
        reached = fold(parameter, leafIndex, leaf, signature[1620:2260]);
    }

    /// @notice Returns true iff the 80 base-4 digits of `digest` sum to `TARGET_SUM` (160).
    /// @dev This is the exact predicate called by `otsLeaf` / `verify`.
    function isCodeword(bytes20 digest) internal pure returns (bool) {
        uint256[CHAINS] memory x = digits(digest);
        uint256 sum;
        for (uint256 i; i < CHAINS; i++) {
            sum += x[i];
        }
        return sum == TARGET_SUM;
    }

    /// @notice Computes the WOTS+C leaf hash for `(parameter, pkRoot, e, message, randomizer, values)`
    ///         together with `isCodeword(digest)`.
    function otsLeaf(
        bytes20 parameter,
        bytes20 pkRoot,
        uint32 e,
        bytes calldata message,
        bytes20 randomizer,
        bytes calldata values
    ) internal pure returns (bool codeword, bytes20 leaf) {
        bytes20 digest = messageDigest(randomizer, parameter, pkRoot, e, message);
        codeword = isCodeword(digest);
        uint256[CHAINS] memory x = digits(digest);
        leaf = th(parameter, adrs(ADRS_WOTS_PK, e, 0, 0), chainEnds(parameter, e, x, values));
    }

    /// @notice `Keccak256(R || P || root || FRAME || M || BE_32(e))[0:20]`.
    function messageDigest(
        bytes20 randomizer,
        bytes20 parameter,
        bytes20 pkRoot,
        uint32 e,
        bytes calldata message
    ) internal pure returns (bytes20) {
        return bytes20(
            keccak256(bytes.concat(randomizer, parameter, pkRoot, FRAME, message, bytes4(e)))
        );
    }

    /// @notice The 80 base-4 digits of `digest`, most significant first (FIPS 205 `base_2b`).
    function digits(bytes20 digest) internal pure returns (uint256[CHAINS] memory x) {
        for (uint256 i; i < CHAINS; i++) {
            x[i] = (uint8(digest[i / 4]) >> (6 - 2 * (i % 4))) & 3;
        }
    }

    /// @notice Walks each of the 80 chains from `x[i]` to position 3 and concatenates the 80 ends.
    function chainEnds(bytes20 parameter, uint32 e, uint256[CHAINS] memory x, bytes calldata values)
        internal
        pure
        returns (bytes memory ends)
    {
        for (uint256 i; i < CHAINS; i++) {
            bytes20 value = bytes20(values[20 * i:20 * i + 20]);
            for (uint256 position = x[i]; position < 3; position++) {
                value = th(
                    parameter, adrs(ADRS_CHAIN, e, uint32(i), uint32(position)), bytes.concat(value)
                );
            }
            ends = bytes.concat(ends, value);
        }
    }

    /// @notice Folds `path` (32 siblings) from `node` at leaf `e` up to the Merkle root.
    function fold(bytes20 parameter, uint32 e, bytes20 node, bytes calldata path)
        internal
        pure
        returns (bytes20)
    {
        for (uint256 level; level < HEIGHT; level++) {
            node = parent(parameter, e, level, node, bytes20(path[20 * level:20 * level + 20]));
        }
        return node;
    }

    /// @notice Computes the parent node at `level + 1` from `node` and `sibling` for leaf `e`.
    function parent(bytes20 parameter, uint32 e, uint256 level, bytes20 node, bytes20 sibling)
        internal
        pure
        returns (bytes20)
    {
        bool swapped = ((e >> level) & 1) == 1;
        return th(
            parameter,
            adrs(ADRS_TREE, 0, uint32(level + 1), uint32(uint64(e) >> (level + 1))),
            swapped ? bytes.concat(sibling, node) : bytes.concat(node, sibling)
        );
    }

    /// @notice `Th(P, A, payload) = Keccak256(P || A || payload)[0:20]`.
    function th(bytes20 parameter, bytes22 a, bytes memory payload)
        internal
        pure
        returns (bytes20)
    {
        return bytes20(keccak256(bytes.concat(parameter, a, payload)));
    }

    /// @notice 22-byte FIPS 205 compressed address at layer 0, tree 0.
    function adrs(uint8 typ, uint32 keypair, uint32 word2, uint32 word3)
        internal
        pure
        returns (bytes22)
    {
        return bytes22(
            bytes.concat(
                bytes1(0), bytes8(0), bytes1(typ), bytes4(keypair), bytes4(word2), bytes4(word3)
            )
        );
    }
}
