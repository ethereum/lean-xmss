// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {LeanXmss} from "../src/LeanXmss.sol";
import {EmbeddedHosts} from "./helpers/EmbeddedHosts.sol";
import {GasModelConformance} from "./helpers/GasModelConformance.sol";
import {LeanXmssVectors} from "./helpers/LeanXmssVectors.sol";
import {Vm} from "./helpers/Vm.sol";

/// @notice Shared conformance base for the four `PC = 4` embedded hosts around the canonical
///         `evm/bytecode/leanxmss.hex` (`809 B`) verifier blob.
abstract contract EmbeddedHostConformance is GasModelConformance {
    address internal constant HOST_RAW = address(0xe001);
    address internal constant HOST_TARGET = address(0xe002);

    bytes internal coreBlob;

    function hostRuntime() internal view virtual returns (bytes memory);
    function expectedHostBytes() internal pure virtual returns (uint256);
    function expectedHostHash() internal pure virtual returns (bytes32);
    function expectedCalldataLength() internal pure virtual returns (uint256);
    function expectedHostOpcodes() internal pure virtual returns (bytes memory);

    function encodeHostCall(
        bytes memory key,
        uint32 leaf,
        bytes memory message,
        bytes memory signature
    ) internal pure virtual returns (bytes memory);

    function gasJsonSection() internal pure override returns (string memory) {
        return "embedded";
    }

    function starvationTarget() internal view override returns (address) {
        return HOST_TARGET;
    }

    function starvationCalldata(LeanXmssVectors.VerifyCase memory c)
        internal
        pure
        override
        returns (bytes memory)
    {
        return encodeHostCall(c.publicKey, c.leafIndex, c.message, c.signature);
    }

    function setUp() public virtual override {
        super.setUp();
        coreBlob = vm.parseBytes(vm.readFile("bytecode/leanxmss.hex"));
        assertEq(coreBlob.length, 809, "core blob length");
        assertEq(uint8(coreBlob[0]), 0x5b, "core blob JUMPDEST");
        assertEq(keccak256(coreBlob), LeanXmss.CORE_CODEHASH, "CORE_CODEHASH");

        bytes memory rawRt = EmbeddedHosts.buildHost(
            coreBlob, EmbeddedHosts.RAW_LEN, 0, 40, 84, 44, false, false
        );
        assertEq(rawRt.length, EmbeddedHosts.RAW_HOST_BYTES, "raw host byte length");
        assertEq(keccak256(rawRt), EmbeddedHosts.RAW_HOST_HASH, "raw host parity with hosts.py");
        vm.etch(HOST_RAW, rawRt);

        bytes memory targetRt = hostRuntime();
        assertEq(targetRt.length, expectedHostBytes(), "host byte length");
        assertEq(keccak256(targetRt), expectedHostHash(), "host runtime parity with hosts.py");
        vm.etch(HOST_TARGET, targetRt);
    }

    function hostBound() internal view returns (uint256) {
        return frameGasBound + expectedHostOverhead();
    }

    /// @notice Executes `HOST_TARGET`: well-sized calldata must return 32-byte `0`/`1` within gas
    ///         bound; wrong-length calldata must revert empty with remaining gas (never a guard
    ///         failure `0xdead` or OOG halt).
    function callHostChecked(bytes memory cd) internal view returns (bool accepted) {
        (bool ok, bytes memory out) = HOST_TARGET.staticcall(cd);
        Vm.Gas memory g = vm.lastFrameGas();
        if (cd.length == expectedCalldataLength()) {
            assertTrue(ok && out.length == 32, "well-sized host call did not return 32 bytes");
            assertLe(g.gasTotalUsed, hostBound(), "host exceeded frame gas bound");
            uint256 word = abi.decode(out, (uint256));
            assertTrue(word <= 1, "host returned non-boolean word");
            return word == 1;
        }
        assertFalse(ok, "wrong-length calldata did not revert");
        assertEq(out.length, 0, "wrong-length calldata reverted with data");
        assertGt(g.gasRemaining, 0, "wrong-length calldata halted with 0 gas");
        assertLe(g.gasTotalUsed, hostBound(), "wrong-length revert exceeded gas bound");
        return false;
    }

    function verifies(
        bytes memory key,
        uint32 leaf,
        bytes memory message,
        bytes memory signature
    ) internal view override returns (bool accepted) {
        uint256 free;
        assembly ("memory-safe") {
            free := mload(0x40)
        }
        accepted = callHostChecked(encodeHostCall(key, leaf, message, signature));
        assembly ("memory-safe") {
            mstore(0x40, free)
        }
    }

    /// @notice Explicitly separates direct-`V` returns (737 well-sized cases) from host-level
    ///         length-guard reverts (23 size-error cases).
    function checkCase(LeanXmssVectors.Case memory listed, LeanXmssVectors.VerifyCase memory c)
        internal
        view
        override
    {
        bytes memory cd = encodeHostCall(c.publicKey, c.leafIndex, c.message, c.signature);
        bool wellSized =
            c.publicKey.length == KEY_LENGTH && c.message.length == MESSAGE_LENGTH
                && c.signature.length == SIGNATURE_LENGTH;
        if (wellSized) {
            assertEq(cd.length, expectedCalldataLength(), listed.path);
            assertEq(callHostChecked(cd), listed.output, listed.path);
        } else {
            assertEq(listed.fails, LeanXmssVectors.SIZE, listed.path);
            assertTrue(cd.length != expectedCalldataLength(), listed.path);
            assertFalse(callHostChecked(cd), listed.path);
        }
    }

    function callForFrameGas(LeanXmssVectors.VerifyCase memory c) internal view override returns (bool) {
        bytes memory cd = encodeHostCall(c.publicKey, c.leafIndex, c.message, c.signature);
        (bool ok, bytes memory out) = HOST_TARGET.staticcall(cd);
        return ok && out.length == 32 && abi.decode(out, (uint256)) == 1;
    }

    function pairedBaselineFrameGas(LeanXmssVectors.VerifyCase memory c)
        internal
        view
        override
        returns (uint256)
    {
        bytes memory rawCd = EmbeddedHosts.rawCalldata(c.publicKey, c.leafIndex, c.message, c.signature);
        (bool ok, bytes memory out) = HOST_RAW.staticcall(rawCd);
        uint256 rawUsed = vm.lastFrameGas().gasTotalUsed;
        assertTrue(ok && out.length == 32 && abi.decode(out, (uint256)) == 1, "paired raw call failed");
        return rawUsed;
    }

    // --- Host structure, opcode allowlist, and calldata sizes --------------------------------

    function test_HostEmbedsCoreVerbatimAtPc4() public view {
        bytes memory rt = HOST_TARGET.code;
        assertGt(rt.length, EmbeddedHosts.ENTRY_PC + coreBlob.length, "host too short");
        assertEq(uint8(rt[0]), 0x61, "PUSH2 trampoline");
        assertEq(uint8(rt[3]), 0x56, "JUMP trampoline");
        bytes memory embedded = new bytes(coreBlob.length);
        for (uint256 i; i < coreBlob.length; i++) {
            embedded[i] = rt[EmbeddedHosts.ENTRY_PC + i];
        }
        assertEq(keccak256(embedded), LeanXmss.CORE_CODEHASH, "embedded core mismatch");
        assertEq(uint8(rt[EmbeddedHosts.ENTRY_PC + coreBlob.length]), 0x5b, "continuation JUMPDEST");
    }

    function test_OnlyHasTheOpcodesOfCoreAndHost() public view {
        EmbeddedHosts.checkOpcodes(vm, coreBlob, EmbeddedHosts.CORE_OPCODES);
        EmbeddedHosts.checkOpcodes(vm, HOST_TARGET.code, expectedHostOpcodes());
    }

    function test_RejectsCalldataOfEveryOtherSize() public view {
        LeanXmssVectors.VerifyCase memory c =
            LeanXmssVectors.load("verify/valid/last_sibling_zeros");
        bytes memory data =
            bytes.concat(encodeHostCall(c.publicKey, c.leafIndex, c.message, c.signature), new bytes(65536));
        uint256 exact = expectedCalldataLength();
        for (uint256 size; size <= 2500; size++) {
            setLength(data, size);
            if (callHostChecked(data) != (size == exact)) {
                revert(string.concat("calldata of ", vm.toString(size), " bytes"));
            }
        }
        setLength(data, exact + 256);
        assertFalse(callHostChecked(data), "+256 bytes");
        setLength(data, exact + 65536);
        assertFalse(callHostChecked(data), "+65536 bytes");
    }

    // --- Changed bits and swapped parts ------------------------------------------------------

    function table_RejectsEveryChangedBit(uint256 validCase) public view {
        assertEq(checkChangedBits(validPaths[validCase], true), BITS);
    }

    function table_RejectsEverySwappedPart(uint256 validCase) public view {
        assertEq(checkSwappedParts(validPaths[validCase], true), PARTS * (PARTS - 1) / 2);
    }
}

/// @notice Minimal raw `PC = 4` host (`2,344 B`: `pk || BE32(e) || msg || sig`).
/// @dev Fuzz wrappers are declared on each concrete contract because Forge 1.9.0 ignores
///      inline `forge-config` directives on inherited abstract methods.
contract EmbeddedRawHostTest is EmbeddedHostConformance {
    function hostRuntime() internal view override returns (bytes memory) {
        return EmbeddedHosts.buildHost(coreBlob, EmbeddedHosts.RAW_LEN, 0, 40, 84, 44, false, false);
    }

    function expectedHostBytes() internal pure override returns (uint256) {
        return EmbeddedHosts.RAW_HOST_BYTES;
    }

    function expectedHostHash() internal pure override returns (bytes32) {
        return EmbeddedHosts.RAW_HOST_HASH;
    }

    function expectedCalldataLength() internal pure override returns (uint256) {
        return EmbeddedHosts.RAW_LEN;
    }

    function expectedHostOpcodes() internal pure override returns (bytes memory) {
        return EmbeddedHosts.RAW_HOST_OPCODES;
    }

    function encodeHostCall(
        bytes memory key,
        uint32 leaf,
        bytes memory message,
        bytes memory signature
    ) internal pure override returns (bytes memory) {
        return EmbeddedHosts.rawCalldata(key, leaf, message, signature);
    }

    /// forge-config: default.fuzz.runs = 16
    /// forge-config: deep.fuzz.runs = 1000
    function testFuzz_NewSignatureFromAValidCase(uint256 which, bytes32 seed) public view {
        checkNewSignatureFromAValidCase(which, seed);
    }

    /// forge-config: default.fuzz.runs = 16
    /// forge-config: deep.fuzz.runs = 1000
    function testFuzz_NewSignatureAtAnyLeaf(uint32 leaf, uint8 shape, bytes32 seed) public view {
        checkNewSignatureAtAnyLeaf(leaf, shape, seed);
    }

    /// forge-config: default.fuzz.runs = 16
    /// forge-config: deep.fuzz.runs = 1000
    function testFuzz_RejectsADigestThatIsNotACodeword(
        uint32 leaf,
        uint8 shape,
        uint8 kind,
        bytes32 seed
    ) public view {
        checkDigestThatIsNotACodeword(leaf, shape, kind, seed);
    }

    /// forge-config: default.fuzz.runs = 256
    /// forge-config: deep.fuzz.runs = 10000
    function testFuzz_RejectsRandomBytes(uint32 leaf, uint8 kind, bytes32 seed) public view {
        checkRandomBytes(leaf, kind, seed);
    }
}

/// @notice Shared unread-filler invariance tests for `builder` and `validator` offset hosts.
abstract contract EmbeddedOffsetsConformance is EmbeddedHostConformance {
    function fillerLength() internal pure virtual returns (uint256);

    function expectedHostOpcodes() internal pure override returns (bytes memory) {
        return EmbeddedHosts.GUARDED_HOST_OPCODES;
    }

    /// @notice Unread filler regions (`44..48` and validator `88..124`) are varied independently
    ///         (holding the other region at zero) and jointly across `0x00`, `0xff`, alternating
    ///         `0x55`/`0xaa`, and hash bytes.
    function test_TheAnswerDoesNotDependOnUnreadFillerBytes() public view {
        string[4] memory paths = [
            "verify/valid/leaf_00000000",
            "verify/valid/leaf_ffffffff",
            "verify/known_answer/verify_reject_message",
            "verify/known_answer/verify_reject_last_path_node"
        ];
        uint256 extra = fillerLength();
        for (uint256 p; p < paths.length; p++) {
            LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(paths[p]);
            bytes memory cd = encodeHostCall(c.publicKey, c.leafIndex, c.message, c.signature);
            assertEq(callHostChecked(cd), c.output, paths[p]);

            // Zero both regions as clean baseline, then vary region A (44..48) alone.
            fillRange(cd, 44, 48, 0);
            fillRange(cd, 88, 88 + extra, 0);
            assertEq(callHostChecked(cd), c.output, paths[p]);
            for (uint256 pat = 1; pat < 4; pat++) {
                fillRange(cd, 44, 48, pat);
                assertEq(callHostChecked(cd), c.output, paths[p]);
            }
            fillRange(cd, 44, 48, 0);

            // Vary region B (88..88+extra) alone while region A is zero, then both dirty together.
            if (extra > 0) {
                for (uint256 pat = 1; pat < 4; pat++) {
                    fillRange(cd, 88, 88 + extra, pat);
                    assertEq(callHostChecked(cd), c.output, paths[p]);
                }
                for (uint256 pat = 1; pat < 4; pat++) {
                    fillRange(cd, 44, 48, pat);
                    fillRange(cd, 88, 88 + extra, pat);
                    assertEq(callHostChecked(cd), c.output, paths[p]);
                }
            }
        }
    }

    function fillRange(bytes memory cd, uint256 from, uint256 to, uint256 pattern) private pure {
        for (uint256 i = from; i < to; i++) {
            cd[i] = patternByte(pattern, i);
        }
    }

    function patternByte(uint256 pattern, uint256 i) private pure returns (bytes1) {
        if (pattern == 0) return 0x00;
        if (pattern == 1) return 0xff;
        if (pattern == 2) return (i & 1) == 0 ? bytes1(0x55) : bytes1(0xaa);
        return bytes1(uint8(uint256(keccak256(abi.encode(pattern, i)))));
    }
}

/// @notice Builder-offset guarded `PC = 4` host (`2,348 B`: `msg@0, e@40, filler4@44, pk@48, sig@88`,
///         dirty memory + stack sentinel + `msize == 0x700` + guard word at `0x6e0`).
contract EmbeddedBuilderHostTest is EmbeddedOffsetsConformance {
    function hostRuntime() internal view override returns (bytes memory) {
        return EmbeddedHosts.buildHost(coreBlob, EmbeddedHosts.BUILDER_LEN, 48, 40, 88, 0, true, false);
    }

    function expectedHostBytes() internal pure override returns (uint256) {
        return EmbeddedHosts.BUILDER_HOST_BYTES;
    }

    function expectedHostHash() internal pure override returns (bytes32) {
        return EmbeddedHosts.BUILDER_HOST_HASH;
    }

    function expectedCalldataLength() internal pure override returns (uint256) {
        return EmbeddedHosts.BUILDER_LEN;
    }

    function expectedHostOverhead() internal pure override returns (uint256) {
        return EmbeddedHosts.BUILDER_OVERHEAD;
    }

    function fillerLength() internal pure override returns (uint256) {
        return 0;
    }

    function encodeHostCall(
        bytes memory key,
        uint32 leaf,
        bytes memory message,
        bytes memory signature
    ) internal pure override returns (bytes memory) {
        return EmbeddedHosts.builderCalldata(key, leaf, message, signature);
    }

    /// forge-config: default.fuzz.runs = 16
    /// forge-config: deep.fuzz.runs = 1000
    function testFuzz_NewSignatureFromAValidCase(uint256 which, bytes32 seed) public view {
        checkNewSignatureFromAValidCase(which, seed);
    }

    /// forge-config: default.fuzz.runs = 16
    /// forge-config: deep.fuzz.runs = 1000
    function testFuzz_NewSignatureAtAnyLeaf(uint32 leaf, uint8 shape, bytes32 seed) public view {
        checkNewSignatureAtAnyLeaf(leaf, shape, seed);
    }

    /// forge-config: default.fuzz.runs = 16
    /// forge-config: deep.fuzz.runs = 1000
    function testFuzz_RejectsADigestThatIsNotACodeword(
        uint32 leaf,
        uint8 shape,
        uint8 kind,
        bytes32 seed
    ) public view {
        checkDigestThatIsNotACodeword(leaf, shape, kind, seed);
    }

    /// forge-config: default.fuzz.runs = 256
    /// forge-config: deep.fuzz.runs = 10000
    function testFuzz_RejectsRandomBytes(uint32 leaf, uint8 kind, bytes32 seed) public view {
        checkRandomBytes(leaf, kind, seed);
    }
}

/// @notice Validator-offset guarded `PC = 4` host (`2,384 B`: `msg@0, e@40, filler4@44, pk@48, filler36@88, sig@124`).
contract EmbeddedValidatorHostTest is EmbeddedOffsetsConformance {
    function hostRuntime() internal view override returns (bytes memory) {
        return EmbeddedHosts.buildHost(coreBlob, EmbeddedHosts.VALIDATOR_LEN, 48, 40, 124, 0, true, false);
    }

    function expectedHostBytes() internal pure override returns (uint256) {
        return EmbeddedHosts.VALIDATOR_HOST_BYTES;
    }

    function expectedHostHash() internal pure override returns (bytes32) {
        return EmbeddedHosts.VALIDATOR_HOST_HASH;
    }

    function expectedCalldataLength() internal pure override returns (uint256) {
        return EmbeddedHosts.VALIDATOR_LEN;
    }

    function expectedHostOverhead() internal pure override returns (uint256) {
        return EmbeddedHosts.VALIDATOR_OVERHEAD;
    }

    function fillerLength() internal pure override returns (uint256) {
        return 36;
    }

    function encodeHostCall(
        bytes memory key,
        uint32 leaf,
        bytes memory message,
        bytes memory signature
    ) internal pure override returns (bytes memory) {
        return EmbeddedHosts.validatorCalldata(key, leaf, message, signature);
    }

    /// forge-config: default.fuzz.runs = 16
    /// forge-config: deep.fuzz.runs = 1000
    function testFuzz_NewSignatureFromAValidCase(uint256 which, bytes32 seed) public view {
        checkNewSignatureFromAValidCase(which, seed);
    }

    /// forge-config: default.fuzz.runs = 16
    /// forge-config: deep.fuzz.runs = 1000
    function testFuzz_NewSignatureAtAnyLeaf(uint32 leaf, uint8 shape, bytes32 seed) public view {
        checkNewSignatureAtAnyLeaf(leaf, shape, seed);
    }

    /// forge-config: default.fuzz.runs = 16
    /// forge-config: deep.fuzz.runs = 1000
    function testFuzz_RejectsADigestThatIsNotACodeword(
        uint32 leaf,
        uint8 shape,
        uint8 kind,
        bytes32 seed
    ) public view {
        checkDigestThatIsNotACodeword(leaf, shape, kind, seed);
    }

    /// forge-config: default.fuzz.runs = 256
    /// forge-config: deep.fuzz.runs = 10000
    function testFuzz_RejectsRandomBytes(uint32 leaf, uint8 kind, bytes32 seed) public view {
        checkRandomBytes(leaf, kind, seed);
    }
}

/// @notice Dirty-padding guarded `PC = 4` host (`2,344 B`, dirty memory + `0xff` in all ignored
///         padding bits of `root`, `P`, `e`, and `m1`).
contract EmbeddedDirtyPadHostTest is EmbeddedHostConformance {
    function hostRuntime() internal view override returns (bytes memory) {
        return EmbeddedHosts.buildHost(coreBlob, EmbeddedHosts.RAW_LEN, 0, 40, 84, 44, true, true);
    }

    function expectedHostBytes() internal pure override returns (uint256) {
        return EmbeddedHosts.DIRTY_PAD_HOST_BYTES;
    }

    function expectedHostHash() internal pure override returns (bytes32) {
        return EmbeddedHosts.DIRTY_PAD_HOST_HASH;
    }

    function expectedCalldataLength() internal pure override returns (uint256) {
        return EmbeddedHosts.RAW_LEN;
    }

    function expectedHostOverhead() internal pure override returns (uint256) {
        return EmbeddedHosts.DIRTY_PAD_OVERHEAD;
    }

    function expectedHostOpcodes() internal pure override returns (bytes memory) {
        return EmbeddedHosts.GUARDED_HOST_OPCODES;
    }

    function encodeHostCall(
        bytes memory key,
        uint32 leaf,
        bytes memory message,
        bytes memory signature
    ) internal pure override returns (bytes memory) {
        return EmbeddedHosts.rawCalldata(key, leaf, message, signature);
    }

    /// @notice Ignored memory padding fields (`root` low 12 B, `P` low 12 B, `e` high 28 B, `m1`
    ///         low 24 B) are varied one field at a time (holding all others zero) and all-dirty
    ///         across `0x00`, `0xff`, alternating `0x55`/`0xaa`, and hash masks, checking exact
    ///         32-byte `0`/`1` return encodings.
    function test_IgnoredPaddingPatternsNeverAffectResult() public {
        address probeHost = address(0xe099);
        bytes12[3] memory p12 = [
            bytes12(type(uint96).max),
            bytes12(0x55aa55aa55aa55aa55aa55aa),
            bytes12(keccak256("pad12"))
        ];
        bytes28[3] memory p28 = [
            bytes28(type(uint224).max),
            bytes28(0xaa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55),
            bytes28(keccak256("pad28"))
        ];
        bytes24[3] memory p24 = [
            bytes24(type(uint192).max),
            bytes24(0xaa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55),
            bytes24(keccak256("pad24"))
        ];

        // Clean zero baseline
        this.assertCustomPaddingConfig(probeHost, bytes12(0), bytes12(0), bytes28(0), bytes24(0));
        // One field at a time (other 3 held at zero)
        for (uint256 i; i < 3; i++) {
            this.assertCustomPaddingConfig(probeHost, p12[i], bytes12(0), bytes28(0), bytes24(0));
            this.assertCustomPaddingConfig(probeHost, bytes12(0), p12[i], bytes28(0), bytes24(0));
            this.assertCustomPaddingConfig(probeHost, bytes12(0), bytes12(0), p28[i], bytes24(0));
            this.assertCustomPaddingConfig(probeHost, bytes12(0), bytes12(0), bytes28(0), p24[i]);
            // All four fields dirty simultaneously
            this.assertCustomPaddingConfig(probeHost, p12[i], p12[(i + 1) % 3], p28[i], p24[(i + 1) % 3]);
        }
    }

    function assertCustomPaddingConfig(
        address probeHost,
        bytes12 rootPad,
        bytes12 paramPad,
        bytes28 ePad,
        bytes24 m1Pad
    ) external {
        vm.etch(
            probeHost,
            EmbeddedHosts.buildCustomPaddingHost(coreBlob, rootPad, paramPad, ePad, m1Pad)
        );
        string[4] memory paths = [
            "verify/valid/leaf_00000000",
            "verify/valid/leaf_ffffffff",
            "verify/known_answer/verify_reject_message",
            "verify/known_answer/verify_reject_last_path_node"
        ];
        for (uint256 p; p < paths.length; p++) {
            LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(paths[p]);
            bytes memory cd = EmbeddedHosts.rawCalldata(c.publicKey, c.leafIndex, c.message, c.signature);
            (bool ok, bytes memory out) = probeHost.staticcall(cd);
            assertTrue(ok, paths[p]);
            assertEq(out, abi.encode(c.output ? uint256(1) : uint256(0)), paths[p]);
        }
    }

    /// forge-config: default.fuzz.runs = 16
    /// forge-config: deep.fuzz.runs = 1000
    function testFuzz_NewSignatureFromAValidCase(uint256 which, bytes32 seed) public view {
        checkNewSignatureFromAValidCase(which, seed);
    }

    /// forge-config: default.fuzz.runs = 16
    /// forge-config: deep.fuzz.runs = 1000
    function testFuzz_NewSignatureAtAnyLeaf(uint32 leaf, uint8 shape, bytes32 seed) public view {
        checkNewSignatureAtAnyLeaf(leaf, shape, seed);
    }

    /// forge-config: default.fuzz.runs = 16
    /// forge-config: deep.fuzz.runs = 1000
    function testFuzz_RejectsADigestThatIsNotACodeword(
        uint32 leaf,
        uint8 shape,
        uint8 kind,
        bytes32 seed
    ) public view {
        checkDigestThatIsNotACodeword(leaf, shape, kind, seed);
    }

    /// forge-config: default.fuzz.runs = 256
    /// forge-config: deep.fuzz.runs = 10000
    function testFuzz_RejectsRandomBytes(uint32 leaf, uint8 kind, bytes32 seed) public view {
        checkRandomBytes(leaf, kind, seed);
    }
}
