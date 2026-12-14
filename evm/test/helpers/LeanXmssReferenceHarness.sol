// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {LeanXmssReference} from "./LeanXmssReference.sol";

/// @notice External harness around `LeanXmssReference` exposing `verify`, `root`, `isCodeword`,
///         and every intermediate trace primitive in its own call frame.
contract LeanXmssReferenceHarness {
    function verify(
        bytes calldata publicKey,
        uint32 leafIndex,
        bytes calldata message,
        bytes calldata signature
    ) external pure returns (bool) {
        return LeanXmssReference.verify(publicKey, leafIndex, message, signature);
    }

    function root(
        bytes calldata publicKey,
        uint32 leafIndex,
        bytes calldata message,
        bytes calldata signature
    ) external pure returns (bool, bytes20) {
        return LeanXmssReference.root(publicKey, leafIndex, message, signature);
    }

    function isCodeword(bytes20 digest) external pure returns (bool) {
        return LeanXmssReference.isCodeword(digest);
    }

    function messageDigest(
        bytes20 randomizer,
        bytes20 parameter,
        bytes20 pkRoot,
        uint32 e,
        bytes calldata message
    ) external pure returns (bytes20) {
        return LeanXmssReference.messageDigest(randomizer, parameter, pkRoot, e, message);
    }

    function digits(bytes20 digest) external pure returns (uint256[80] memory) {
        return LeanXmssReference.digits(digest);
    }

    function chainEnds(bytes20 parameter, uint32 e, uint256[80] memory x, bytes calldata values)
        external
        pure
        returns (bytes memory)
    {
        return LeanXmssReference.chainEnds(parameter, e, x, values);
    }

    function otsLeaf(
        bytes20 parameter,
        bytes20 pkRoot,
        uint32 e,
        bytes calldata message,
        bytes20 randomizer,
        bytes calldata values
    ) external pure returns (bool, bytes20) {
        return LeanXmssReference.otsLeaf(parameter, pkRoot, e, message, randomizer, values);
    }

    function parent(bytes20 parameter, uint32 e, uint256 level, bytes20 node, bytes20 sibling)
        external
        pure
        returns (bytes20)
    {
        return LeanXmssReference.parent(parameter, e, level, node, sibling);
    }
}
