// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {LeanXmssReference} from "./LeanXmssReference.sol";

/// @notice Builds leanXMSS signatures without a secret key for differential fuzz tests.
/// @dev Starts from explicit chain starts (`OneTimeKey`), folds a sibling path to fix `root`,
///      searches for a randomizer whose digest under `root` has the target digit sum, and emits
///      each chain at its digit (`R (20) || values[80] (1600) || path[32] (640)` = 2,260 bytes).
library LeanXmssBuilder {
    uint256 internal constant N = 20;
    uint256 internal constant CHAINS = 80;
    uint256 internal constant HEIGHT = 32;
    uint256 internal constant KEY_LENGTH = 40;
    uint256 internal constant MESSAGE_LENGTH = 40;
    uint256 internal constant SIGNATURE_LENGTH = 2260;

    /// Byte offsets inside a 2,260-byte signature.
    uint256 internal constant RANDOMIZER = 0;
    uint256 internal constant VALUES = 20;
    uint256 internal constant SIBLINGS = 1620;

    uint256 internal constant TARGET_SUM = 160;

    struct OneTimeKey {
        bytes20 parameter;
        uint32 leaf;
        bytes20[4][80] chains;
        bytes20 leafHash;
    }

    /// @notice Reads the 20-byte randomizer at offset 0 of a signature.
    function randomizerOf(bytes memory signature) internal pure returns (bytes20 randomizer) {
        require(signature.length >= N, "bad signature length");
        assembly ("memory-safe") {
            randomizer := shl(96, shr(96, mload(add(signature, 0x20))))
        }
    }

    /// @notice Reads the 20-byte root (`key[0:20]`) of a 40-byte public key.
    function rootOf(bytes memory key) internal pure returns (bytes20 root) {
        require(key.length == KEY_LENGTH, "bad key length");
        assembly ("memory-safe") {
            root := shl(96, shr(96, mload(add(key, 0x20))))
        }
    }

    /// @notice Reads the 20-byte public parameter (`key[20:40]`) of a 40-byte public key.
    function parameterOf(bytes memory key) internal pure returns (bytes20 parameter) {
        require(key.length == KEY_LENGTH, "bad key length");
        assembly ("memory-safe") {
            parameter := shl(96, shr(96, mload(add(key, 0x34))))
        }
    }

    /// @notice Concatenates `root || parameter` into a 40-byte public key.
    function keyOf(bytes20 root, bytes20 parameter) internal pure returns (bytes memory) {
        return bytes.concat(root, parameter);
    }

    /// @notice Deterministic 40-byte message derived from `seed`.
    function messageOf(bytes32 seed) internal pure returns (bytes memory) {
        return bytes.concat(
            keccak256(abi.encode(seed, "message")), bytes8(keccak256(abi.encode(seed, "tail")))
        );
    }

    function digestInput(
        bytes20 randomizer,
        bytes20 parameter,
        bytes20 pkRoot,
        uint32 leaf,
        bytes memory message
    ) private pure returns (bytes memory) {
        require(message.length == MESSAGE_LENGTH, "bad message length");
        return bytes.concat(
            randomizer, parameter, pkRoot, LeanXmssReference.FRAME, message, bytes4(leaf)
        );
    }

    /// @notice Finds the first randomizer `seed[0:12] || BE64(counter)` whose 20-byte digest under
    ///         `(parameter, pkRoot, leaf, message)` has base-4 digit sum equal to `sum`.
    function search(
        bytes20 parameter,
        bytes20 pkRoot,
        uint32 leaf,
        bytes memory message,
        bytes32 seed,
        uint256 sum
    ) internal pure returns (bytes20 randomizer) {
        bytes memory input = digestInput(bytes20(0), parameter, pkRoot, leaf, message);
        bytes32 high = seed & bytes32(bytes12(type(uint96).max));
        assembly ("memory-safe") {
            let start := add(input, 0x20)
            let paramHead := and(mload(start), 0xffffffffffffffffffffffff)
            for { let counter := 0 } 1 { counter := add(counter, 1) } {
                randomizer := or(high, shl(96, counter))
                mstore(start, or(randomizer, paramHead))
                let digits := shr(96, keccak256(start, 124))
                let x := add(
                    and(digits, 0x3333333333333333333333333333333333333333),
                    and(shr(2, digits), 0x3333333333333333333333333333333333333333)
                )
                x := add(
                    and(x, 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f),
                    and(shr(4, x), 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f)
                )
                if eq(byte(12, mul(x, 0x0101010101010101010101010101010101010101)), sum) { break }
            }
        }
    }

    /// @notice Fills `data[from:to]` with deterministic pseudorandom bytes derived from `seed`.
    function fill(bytes memory data, uint256 from, uint256 to, bytes32 seed) internal pure {
        bytes32 word;
        for (uint256 i = from; i < to; i++) {
            if ((i - from) % 32 == 0) word = keccak256(abi.encode(seed, i));
            data[i] = word[(i - from) % 32];
        }
    }

    /// @notice Builds a one-time key at `(parameter, leaf)` from `seed`.
    function buildOneTime(bytes20 parameter, uint32 leaf, bytes32 seed)
        internal
        pure
        returns (OneTimeKey memory otk)
    {
        otk.parameter = parameter;
        otk.leaf = leaf;
        bytes memory ends = new bytes(CHAINS * N);
        for (uint256 i; i < CHAINS; i++) {
            bytes20 value = bytes20(keccak256(abi.encode(seed, "chain start", i)));
            otk.chains[i][0] = value;
            for (uint256 pos; pos < 3; pos++) {
                value = LeanXmssReference.th(
                    parameter,
                    LeanXmssReference.adrs(
                        LeanXmssReference.ADRS_CHAIN, leaf, uint32(i), uint32(pos)
                    ),
                    bytes.concat(value)
                );
                otk.chains[i][pos + 1] = value;
            }
            for (uint256 k; k < N; k++) {
                ends[i * N + k] = value[k];
            }
        }
        otk.leafHash = LeanXmssReference.th(
            parameter, LeanXmssReference.adrs(LeanXmssReference.ADRS_WOTS_PK, leaf, 0, 0), ends
        );
    }

    /// @notice Builds a deterministic 640-byte Merkle sibling path from `seed`.
    function pathOf(bytes32 seed) internal pure returns (bytes memory path) {
        path = new bytes(HEIGHT * N);
        fill(path, 0, path.length, keccak256(abi.encode(seed, "path")));
    }

    /// @notice Folds `path` (640 bytes) above `otk.leafHash` to obtain the 20-byte root.
    function foldPath(OneTimeKey memory otk, bytes memory path)
        internal
        pure
        returns (bytes20 node)
    {
        require(path.length == HEIGHT * N, "bad path length");
        node = otk.leafHash;
        for (uint256 level; level < HEIGHT; level++) {
            bytes20 sibling;
            uint256 offset = 0x20 + level * N;
            assembly ("memory-safe") {
                sibling := shl(96, shr(96, mload(add(path, offset))))
            }
            node = LeanXmssReference.parent(otk.parameter, otk.leaf, level, node, sibling);
        }
    }

    /// @notice Opens `otk` at the digits of `digest`, returning a 2,260-byte signature.
    function openSignature(
        OneTimeKey memory otk,
        bytes20 randomizer,
        bytes20 digest,
        bytes memory path
    ) internal pure returns (bytes memory built) {
        require(path.length == HEIGHT * N, "bad path length");
        uint256[CHAINS] memory ds = LeanXmssReference.digits(digest);
        bytes memory values = new bytes(CHAINS * N);
        for (uint256 i; i < CHAINS; i++) {
            bytes20 value = otk.chains[i][ds[i]];
            for (uint256 k; k < N; k++) {
                values[i * N + k] = value[k];
            }
        }
        built = bytes.concat(randomizer, values, path);
    }

    /// @notice Encodes 80 base-4 digits (most significant first) into a 20-byte digest.
    function digestOf(uint8[80] memory digits) internal pure returns (bytes20) {
        bytes memory digest = new bytes(N);
        for (uint256 i; i < digits.length; i++) {
            digest[i / 4] |= bytes1(digits[i] << uint8(6 - 2 * (i % 4)));
        }
        return bytes20(digest);
    }

    /// @notice Four permutations over `0..79` (`gcd(37, 80) == gcd(29, 80) == 1`).
    function placeOf(uint256 order, uint256 k) internal pure returns (uint256) {
        if (order == 0) return k;
        if (order == 1) return 79 - k;
        return order == 2 ? (37 * k + 11) % 80 : (29 * k) % 80;
    }
}
