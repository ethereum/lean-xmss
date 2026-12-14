// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {EmbeddedHostHashes} from "./EmbeddedHostHashes.sol";
import {Vm} from "./Vm.sol";

/// @notice Shared `PC = 4` host builder, generated host hash references (verified against
///         `evm/scripts/hosts.py --check`), calldata encoders, and exact opcode allowlist checker.
library EmbeddedHosts {
    uint256 internal constant ENTRY_PC = 4;
    uint256 internal constant MEMORY_END = 0x6e0;

    uint16 internal constant RAW_LEN = 2344;
    uint16 internal constant BUILDER_LEN = 2348;
    uint16 internal constant VALIDATOR_LEN = 2384;

    uint256 internal constant BUILDER_OVERHEAD = 2313;
    uint256 internal constant VALIDATOR_OVERHEAD = 2313;
    uint256 internal constant DIRTY_PAD_OVERHEAD = 2337;

    bytes32 internal constant RAW_HOST_HASH = EmbeddedHostHashes.RAW_HOST_HASH;
    bytes32 internal constant BUILDER_HOST_HASH = EmbeddedHostHashes.BUILDER_HOST_HASH;
    bytes32 internal constant VALIDATOR_HOST_HASH = EmbeddedHostHashes.VALIDATOR_HOST_HASH;
    bytes32 internal constant DIRTY_PAD_HOST_HASH = EmbeddedHostHashes.DIRTY_PAD_HOST_HASH;

    uint256 internal constant RAW_HOST_BYTES = EmbeddedHostHashes.RAW_HOST_BYTES;
    uint256 internal constant BUILDER_HOST_BYTES = EmbeddedHostHashes.BUILDER_HOST_BYTES;
    uint256 internal constant VALIDATOR_HOST_BYTES = EmbeddedHostHashes.VALIDATOR_HOST_BYTES;
    uint256 internal constant DIRTY_PAD_HOST_BYTES = EmbeddedHostHashes.DIRTY_PAD_HOST_BYTES;

    /// Exact opcode allowlists (excluding PUSH0..PUSH32, DUP1..DUP16, SWAP1..SWAP16).
    bytes internal constant CORE_OPCODES =
        hex"0102031015161718191a1b1c2035375051525356575b";
    bytes internal constant STANDALONE_OPCODES =
        hex"010203101115161718191a1b1c20343536375051525356575bf3fd";
    bytes internal constant RAW_HOST_OPCODES =
        hex"0102031015161718191a1b1c203536375051525356575bf3fd";
    bytes internal constant GUARDED_HOST_OPCODES =
        hex"0102031015161718191a1b1c20353637505152535657595bf3fd";

    function continuation(uint256 contPc, bool dirtyMem) private pure returns (bytes memory) {
        if (!dirtyMem) return hex"5b60205ff3";
        bytes2 fail = bytes2(uint16(contPc + 1 + 32));
        bytes memory p1 = bytes.concat(
            hex"5b63cafebabe1861", fail, hex"575961", bytes2(uint16(MEMORY_END + 32)), hex"1861", fail, hex"57"
        );
        bytes memory p2 = bytes.concat(
            hex"61", bytes2(uint16(MEMORY_END)), hex"511961", fail, hex"5760205ff35b61dead5f5260205ffd"
        );
        return bytes.concat(p1, p2);
    }

    function dirtyMemFill(uint256 dispatchPc) private pure returns (bytes memory) {
        return bytes.concat(
            hex"5f5b5f1981526020018061",
            bytes2(uint16(MEMORY_END + 32)),
            hex"1861",
            bytes2(uint16(dispatchPc + 11)),
            hex"5750"
        );
    }

    function assembleHost(
        bytes memory core,
        bytes memory cont,
        uint256 dispatchPc,
        uint16 expectedLen,
        bytes memory body
    ) private pure returns (bytes memory) {
        uint256 revertPc = dispatchPc + 10 + body.length;
        require(revertPc < 0x10000, "revert pc overflow");
        bytes memory dispHead = bytes.concat(
            hex"5b3661", bytes2(expectedLen), hex"1861", bytes2(uint16(revertPc)), hex"57"
        );
        bytes memory dispatch = bytes.concat(bytes.concat(dispHead, body), hex"5b5f5ffd");
        bytes memory prefix = bytes.concat(hex"61", bytes2(uint16(dispatchPc)), hex"56");
        return bytes.concat(bytes.concat(bytes.concat(prefix, core), cont), dispatch);
    }

    /// @notice Builds the exact `PC = 4` host runtime matching `evm/gen.py:BUILD_HOST` and `evm/scripts/hosts.py`.
    function buildHost(
        bytes memory core,
        uint16 expectedLen,
        uint8 keyOff,
        uint8 eOff,
        uint8 sigOff,
        uint8 msgOff,
        bool dirtyMem,
        bool dirtyPadding
    ) internal pure returns (bytes memory) {
        uint256 contPc = ENTRY_PC + core.length;
        bytes memory cont = continuation(contPc, dirtyMem);
        uint256 dispatchPc = contPc + cont.length;
        require(dispatchPc < 0x10000, "dispatch pc overflow");

        bytes memory body;
        if (dirtyMem) body = dirtyMemFill(dispatchPc);
        body = bytes.concat(body, hex"60", bytes1(sigOff), hex"602052");
        if (keyOff == 0) body = bytes.concat(body, hex"5f35");
        else body = bytes.concat(body, hex"60", bytes1(keyOff), hex"35");
        if (dirtyPadding) body = bytes.concat(body, hex"6bffffffffffffffffffffffff17");
        body = bytes.concat(body, hex"604052");
        body = bytes.concat(body, hex"60", bytes1(keyOff + 20), hex"35");
        if (dirtyPadding) body = bytes.concat(body, hex"6bffffffffffffffffffffffff17");
        body = bytes.concat(body, hex"606052");
        body = bytes.concat(body, hex"60", bytes1(eOff), hex"3560e01c");
        if (dirtyPadding) {
            body = bytes.concat(
                body, hex"7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000017"
            );
        }
        body = bytes.concat(body, hex"608052");
        if (msgOff == 0) body = bytes.concat(body, hex"5f3560a052");
        else body = bytes.concat(body, hex"60", bytes1(msgOff), hex"3560a052");
        body = bytes.concat(body, hex"60", bytes1(msgOff + 32), hex"35");
        if (dirtyPadding) {
            body = bytes.concat(
                body, hex"77ffffffffffffffffffffffffffffffffffffffffffffffff17"
            );
        }
        body = bytes.concat(body, hex"60c052");
        if (dirtyMem) body = bytes.concat(body, hex"63cafebabe");
        body = bytes.concat(body, hex"600456");

        return assembleHost(core, cont, dispatchPc, expectedLen, body);
    }

    /// @notice Builds a parameterized dirty-padding host with arbitrary ignored padding bytes in
    ///         `root` (low 12 B), `P` (low 12 B), `e` (high 28 B), and `m1` (low 24 B).
    function buildCustomPaddingHost(
        bytes memory core,
        bytes12 rootPad,
        bytes12 paramPad,
        bytes28 ePad,
        bytes24 m1Pad
    ) internal pure returns (bytes memory) {
        uint256 contPc = ENTRY_PC + core.length;
        bytes memory cont = continuation(contPc, true);
        uint256 dispatchPc = contPc + cont.length;
        require(dispatchPc < 0x10000, "dispatch pc overflow");

        bytes memory head = bytes.concat(
            dirtyMemFill(dispatchPc),
            hex"6054602052",
            hex"5f3573ffffffffffffffffffffffffffffffffffffffff60601b166b", rootPad, hex"17604052",
            hex"60143573ffffffffffffffffffffffffffffffffffffffff60601b166b", paramPad, hex"17606052"
        );
        bytes memory tail = bytes.concat(
            hex"60283560e01c7f", ePad, hex"0000000017608052",
            hex"602c3560a052",
            hex"604c3567ffffffffffffffff60c01b1677", m1Pad, hex"1760c052",
            hex"63cafebabe600456"
        );
        return assembleHost(core, cont, dispatchPc, RAW_LEN, bytes.concat(head, tail));
    }

    function rawCalldata(bytes memory key, uint32 leaf, bytes memory message, bytes memory signature)
        internal
        pure
        returns (bytes memory)
    {
        return bytes.concat(key, bytes4(leaf), message, signature);
    }

    function builderCalldata(
        bytes memory key,
        uint32 leaf,
        bytes memory message,
        bytes memory signature
    ) internal pure returns (bytes memory) {
        bytes4 f4 = bytes4(keccak256(abi.encode(key, leaf, message, signature)));
        return bytes.concat(message, bytes4(leaf), f4, key, signature);
    }

    function validatorCalldata(
        bytes memory key,
        uint32 leaf,
        bytes memory message,
        bytes memory signature
    ) internal pure returns (bytes memory) {
        bytes32 h = keccak256(abi.encode(key, leaf, message, signature));
        bytes4 f4 = bytes4(h);
        bytes memory f36 =
            bytes.concat(keccak256(abi.encode(h, uint256(1))), bytes4(keccak256(abi.encode(h, uint256(2)))));
        return bytes.concat(message, bytes4(leaf), f4, key, f36, signature);
    }

    /// @notice Verifies `runtime` contains every opcode in `allowed` and no other non-PUSH/DUP/SWAP opcode.
    function checkOpcodes(Vm vm, bytes memory runtime, bytes memory allowed) internal pure {
        require(runtime.length > 0, "empty runtime");
        bool[256] memory found;
        for (uint256 i; i < runtime.length; i++) {
            uint8 op = uint8(runtime[i]);
            found[op] = true;
            if (op >= 0x60 && op <= 0x7f) i += op - 0x5f;
        }
        bool[256] memory listed;
        for (uint256 i; i < allowed.length; i++) {
            listed[uint8(allowed[i])] = true;
        }
        for (uint256 op; op < 256; op++) {
            if (op >= 0x5f && op <= 0x9f) continue;
            if (found[op] != listed[op]) {
                revert(string.concat("opcode allowlist mismatch at ", vm.toString(op)));
            }
        }
    }
}
