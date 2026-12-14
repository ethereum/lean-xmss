// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {ILeanXmss} from "../src/ILeanXmss.sol";
import {LeanXmss} from "../src/LeanXmss.sol";
import {LeanXmssDeployer} from "../src/LeanXmssDeployer.sol";
import {EmbeddedHosts} from "./helpers/EmbeddedHosts.sol";
import {GasModelConformance} from "./helpers/GasModelConformance.sol";
import {LeanXmssBuilder} from "./helpers/LeanXmssBuilder.sol";
import {LeanXmssVectors} from "./helpers/LeanXmssVectors.sol";
import {Vm} from "./helpers/Vm.sol";

/// @notice Helper contract exercising `LeanXmss` internal library entry points (`verify`,
///         `verifyMemory`, `verifyChecked`, `isValidVerifier`, `requireValidVerifier`) and
///         checking memory / free-memory-pointer / zero-slot preservation across back-to-back calls.
contract LeanXmssLibCaller {
    function callVerify(
        ILeanXmss verifier,
        bytes20 root,
        bytes20 P,
        uint32 e,
        bytes32 m0,
        bytes8 m1,
        bytes calldata sig
    ) external pure returns (bool) {
        return LeanXmss.verify(verifier, root, P, e, m0, m1, sig);
    }

    function callVerifyMemory(
        ILeanXmss verifier,
        bytes20 root,
        bytes20 P,
        uint32 e,
        bytes32 m0,
        bytes8 m1,
        bytes memory sig
    ) external pure returns (bool) {
        return LeanXmss.verifyMemory(verifier, root, P, e, m0, m1, sig);
    }

    function callVerifyChecked(
        address verifier,
        bytes20 root,
        bytes20 P,
        uint32 e,
        bytes32 m0,
        bytes8 m1,
        bytes calldata sig
    ) external view returns (bool) {
        return LeanXmss.verifyChecked(verifier, root, P, e, m0, m1, sig);
    }

    function checkValid(address verifier) external view returns (bool) {
        return LeanXmss.isValidVerifier(verifier);
    }

    function requireValid(address verifier) external view returns (address) {
        return address(LeanXmss.requireValidVerifier(verifier));
    }

    function verifyTwoAfterAlloc(
        ILeanXmss verifier,
        bytes20[2] calldata roots,
        bytes20[2] calldata params,
        uint32[2] calldata leaves,
        bytes32[2] calldata m0s,
        bytes8[2] calldata m1s,
        bytes[2] calldata sigs,
        uint256 allocSize
    ) external pure returns (bool first, bool second) {
        bytes memory buf = new bytes(allocSize);
        for (uint256 i; i < allocSize; i++) {
            buf[i] = bytes1(uint8(i * 31 + 7));
        }
        bytes32 beforeHash = keccak256(buf);
        bytes32 freeBefore;
        assembly ("memory-safe") {
            freeBefore := mload(0x40)
        }
        first = LeanXmss.verify(verifier, roots[0], params[0], leaves[0], m0s[0], m1s[0], sigs[0]);
        second = LeanXmss.verifyMemory(
            verifier, roots[1], params[1], leaves[1], m0s[1], m1s[1], sigs[1]
        );
        bytes32 freeAfter;
        bytes32 zeroSlot;
        assembly ("memory-safe") {
            freeAfter := mload(0x40)
            zeroSlot := mload(0x60)
        }
        require(freeAfter >= freeBefore && zeroSlot == 0, "memory invariant broken");
        require(buf.length == allocSize && keccak256(buf) == beforeHash, "caller buffer clobbered");
    }
}

/// @notice Full conformance suite for `LeanXmssStandalone` (`968 B` via `LeanXmssDeployer.deploy()`)
///         and the `LeanXmss` Solidity library.
contract StandaloneConformanceTest is GasModelConformance {
    address internal constant REVERT_PROBE = address(uint160(uint256(keccak256("leanxmss-revert-probe"))));
    ILeanXmss internal standalone;
    LeanXmssLibCaller internal libCaller;
    uint256 internal staticRevertOverhead;
    uint256 internal fundedRevertOverhead;

    function setUp() public override {
        super.setUp();
        standalone = LeanXmssDeployer.deploy();
        libCaller = new LeanXmssLibCaller();
        vm.deal(address(this), 10 ether);
        vm.etch(REVERT_PROBE, hex"5f80fd");
        address probe = REVERT_PROBE;
        assembly ("memory-safe") {
            pop(staticcall(10000, probe, 0, 0, 0, 0))
        }
        staticRevertOverhead = calibrateCleanRevertOverhead(probe, false, 0);
        fundedRevertOverhead = calibrateCleanRevertOverhead(probe, true, 1);
    }

    function calibrateCleanRevertOverhead(address target, bool useCall, uint256 val)
        internal
        returns (uint256)
    {
        bool ok;
        uint256 beforeGas;
        uint256 afterGas;
        if (useCall) {
            assembly ("memory-safe") {
                beforeGas := gas()
                ok := call(10000, target, val, 0, 0, 0, 0)
                afterGas := gas()
            }
        } else {
            assembly ("memory-safe") {
                beforeGas := gas()
                ok := staticcall(10000, target, 0, 0, 0, 0)
                afterGas := gas()
            }
        }
        Vm.Gas memory g = vm.lastFrameGas();
        uint256 spent = beforeGas - afterGas;
        require(!ok && g.gasRemaining > 0 && spent >= g.gasTotalUsed, "revert overhead calibration");
        return spent - g.gasTotalUsed;
    }

    function gasJsonSection() internal pure override returns (string memory) {
        return "standalone";
    }

    function starvationTarget() internal view override returns (address) {
        return address(standalone);
    }

    function starvationCalldata(LeanXmssVectors.VerifyCase memory c)
        internal
        pure
        override
        returns (bytes memory)
    {
        return encodeVerifyCall(c.publicKey, c.leafIndex, c.message, c.signature);
    }

    /// @notice Fixed-field `ILeanXmss.verify` cannot represent non-40-byte public keys (3 cases in
    ///         `length`) or non-40-byte messages (3 cases in `length`).
    function skipReason(bytes memory key, bytes memory message, bytes memory)
        internal
        pure
        override
        returns (uint8)
    {
        if (key.length != KEY_LENGTH) return 1;
        if (message.length != MESSAGE_LENGTH) return 2;
        return 0;
    }

    function expectedSkippedByReason(string memory suite)
        internal
        pure
        override
        returns (uint256 wrongKeyLen, uint256 wrongMsgLen)
    {
        if (LeanXmssVectors.eq(suite, "length")) return (3, 3);
        return (0, 0);
    }

    function encodeVerifyCall(
        bytes memory key,
        uint32 leaf,
        bytes memory message,
        bytes memory signature
    ) internal pure returns (bytes memory) {
        bytes32 root = bytes32(LeanXmssBuilder.rootOf(key));
        bytes32 param = bytes32(LeanXmssBuilder.parameterOf(key));
        bytes32 m0;
        bytes8 m1;
        assembly ("memory-safe") {
            m0 := mload(add(message, 0x20))
            m1 := mload(add(message, 0x40))
        }
        return abi.encodeWithSelector(
            ILeanXmss.verify.selector, root, param, leaf, m0, bytes32(m1), signature
        );
    }

    /// @notice Calls `standalone` directly with transient memory reclaimed so 18,752-bit loops run
    ///         in constant memory. Enforces exact 32-byte `0`/`1` return and `<= frameGasBound`.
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
        bytes memory cd = encodeVerifyCall(key, leaf, message, signature);
        (bool ok, bytes memory out) = address(standalone).staticcall(cd);
        uint256 used = vm.lastFrameGas().gasTotalUsed;
        assertTrue(ok && out.length == 32, "standalone did not return 32 bytes");
        assertLe(used, frameGasBound, "standalone exceeded frame gas bound");
        uint256 word = abi.decode(out, (uint256));
        assertTrue(word <= 1, "standalone returned non-boolean word");
        accepted = word == 1;
        assembly ("memory-safe") {
            mstore(0x40, free)
        }
    }

    function callForFrameGas(LeanXmssVectors.VerifyCase memory c) internal view override returns (bool) {
        bytes memory cd = encodeVerifyCall(c.publicKey, c.leafIndex, c.message, c.signature);
        (bool ok, bytes memory out) = address(standalone).staticcall(cd);
        return ok && out.length == 32 && abi.decode(out, (uint256)) == 1;
    }

    // --- Deployer, codehash, and exact opcode allowlist --------------------------------------

    function test_DeployerAndDeterministicAddress() public {
        bytes32 salt = keccak256("leanxmss-conformance-salt");
        address predicted = LeanXmssDeployer.computeAddress(address(this), salt);
        ILeanXmss created = LeanXmssDeployer.deployDeterministic(salt);
        assertEq(address(created), predicted, "CREATE2 address mismatch");
        assertEq(address(created).codehash, LeanXmss.RUNTIME_CODEHASH, "RUNTIME_CODEHASH");
        assertEq(keccak256(LeanXmssDeployer.initCode()), LeanXmssDeployer.INIT_CODE_HASH, "INIT_CODE_HASH");
        assertEq(address(standalone).code.length, 968, "standalone runtime size");
    }

    function test_OnlyHasTheOpcodesOfStandalone() public view {
        EmbeddedHosts.checkOpcodes(vm, address(standalone).code, EmbeddedHosts.STANDALONE_OPCODES);
    }

    // --- Exact dispatcher ABI & callvalue policy (`evm/gen.py:447-469`) ----------------------

    function test_DispatcherPolicyAndFundedCallvalue() public {
        LeanXmssVectors.VerifyCase memory c =
            LeanXmssVectors.load("verify/known_answer/verify_valid");
        bytes memory validCd = encodeVerifyCall(c.publicKey, c.leafIndex, c.message, c.signature);
        assertEq(validCd.length, 2500, "canonical ABI calldata length");

        // 1. Empty and short heads (0..227 bytes) revert with empty data.
        bytes memory shortCd = bytes.concat(validCd);
        for (uint256 len; len < 0xe4; len++) {
            setLength(shortCd, len);
            assertRevertsEmpty(shortCd, string.concat("short head ", vm.toString(len)));
        }

        // 2. Every single bit flip of the 4-byte selector reverts with empty data.
        bytes memory badSel = bytes.concat(validCd);
        for (uint256 bit; bit < 32; bit++) {
            badSel[bit / 8] ^= bytes1(uint8(1 << (bit % 8)));
            assertRevertsEmpty(badSel, string.concat("selector bit ", vm.toString(bit)));
            badSel[bit / 8] ^= bytes1(uint8(1 << (bit % 8)));
        }

        // 3. Every single one of the 608 static padding bits (76 bytes x 8 bits) independently dirty -> empty revert:
        //    root[20..31] (cd 4+20..4+31), P[20..31] (cd 36+20..36+31),
        //    e[0..27] (cd 68..95), m1[8..31] (cd 132+8..132+31).
        assertDirtyPaddingRangeReverts(validCd, 4 + 20, 4 + 32, "root pad");
        assertDirtyPaddingRangeReverts(validCd, 36 + 20, 36 + 32, "P pad");
        assertDirtyPaddingRangeReverts(validCd, 68, 68 + 28, "e high pad");
        assertDirtyPaddingRangeReverts(validCd, 132 + 8, 132 + 32, "m1 low pad");

        // 3b. Multi-field canceling dirty padding (catches `or` -> `add`/`sub`/`xor` in combined check).
        {
            bytes memory rp = bytes.concat(validCd);
            rp[4 + 20] = 0x80;
            rp[36 + 20] = 0x80;
            assertRevertsEmpty(rp, "canceling root+P dirty padding");

            bytes memory rm = bytes.concat(validCd);
            rm[4 + 20] = 0x80;
            rm[132 + 8] = 0x80;
            assertRevertsEmpty(rm, "canceling root+m1 dirty padding");

            bytes memory emXor = bytes.concat(validCd);
            emXor[68 + 19] = 0x01;
            emXor[132 + 31] = 0x01;
            assertRevertsEmpty(emXor, "canceling e+m1 xor/sub dirty padding");

            bytes memory emAdd = bytes.concat(validCd);
            emAdd[68 + 19] = 0x01;
            for (uint256 p = 132 + 8; p < 132 + 32; p++) {
                emAdd[p] = 0xff;
            }
            assertRevertsEmpty(emAdd, "canceling e+m1 add-wrap dirty padding");
        }

        // 4. Non-canonical sigOff != 0xc0 -> empty revert.
        uint256[5] memory badOffs = [uint256(0), 0xa0, 0xc1, 0xe0, type(uint256).max];
        for (uint256 i; i < badOffs.length; i++) {
            bytes memory cd = bytes.concat(validCd);
            writeWord(cd, 0xa4, badOffs[i]);
            assertRevertsEmpty(cd, "bad sigOff");
        }

        // 5. Overrun, huge, and wraparound sigLen -> empty revert.
        uint256[5] memory badLens = [
            validCd.length - 0xe4 + 1,
            uint256(1) << 64,
            uint256(1) << 128,
            type(uint256).max - 0xe3,
            type(uint256).max
        ];
        for (uint256 i; i < badLens.length; i++) {
            bytes memory cd = bytes.concat(validCd);
            writeWord(cd, 0xc4, badLens[i]);
            assertRevertsEmpty(cd, "overrun/huge sigLen");
        }

        // 6. Legal unpadded 2,488 B (`0xe4 + 2260`) returns 1; 2,487 B reverts empty!
        bytes memory unpadded = bytes.concat(validCd);
        setLength(unpadded, 0xe4 + SIGNATURE_LENGTH);
        assertReturnsWord(unpadded, 1, "unpadded 2488 B");
        setLength(unpadded, 0xe4 + SIGNATURE_LENGTH - 1);
        assertRevertsEmpty(unpadded, "truncated 2487 B");

        // 7. Legal dirty ABI dynamic padding (`2,488..2,500`) and trailing bytes (`2,552 B`) return 1.
        bytes memory dirtyDyn = bytes.concat(validCd);
        for (uint256 i = 0xe4 + SIGNATURE_LENGTH; i < dirtyDyn.length; i++) {
            dirtyDyn[i] = 0xff;
        }
        assertReturnsWord(dirtyDyn, 1, "dirty dynamic padding");
        bytes memory trailing = bytes.concat(dirtyDyn, new bytes(52));
        for (uint256 i = dirtyDyn.length; i < trailing.length; i++) {
            trailing[i] = 0xaa;
        }
        assertReturnsWord(trailing, 1, "trailing bytes");

        // 8. Well-formed wrong sigLen (0, 2259, 2261, +256, +65536, 262144) returns exact 32-byte 0
        //    under bounded gas (NOT revert and NOT unbounded CALLDATASIZE memory expansion!).
        uint256[6] memory wrongLens = [uint256(0), 2259, 2261, SIGNATURE_LENGTH + 256, SIGNATURE_LENGTH + 65536, 262144];
        address target = address(standalone);
        for (uint256 i; i < wrongLens.length; i++) {
            bytes memory paddedSig = new bytes(wrongLens[i]);
            bytes memory wrongCd = encodeVerifyCall(c.publicKey, c.leafIndex, c.message, paddedSig);
            bool okWrong;
            uint256 wrongRetSize;
            uint256 retWord;
            assembly ("memory-safe") {
                mstore(0x00, 1)
                okWrong := staticcall(100000, target, add(wrongCd, 0x20), mload(wrongCd), 0x00, 0x20)
                wrongRetSize := returndatasize()
                retWord := mload(0x00)
            }
            assertTrue(okWrong && wrongRetSize == 32 && retWord == 0, "wrong sigLen returns 0 within 100k gas");
        }

        // 9. Funded ordinary call: `value = 1` reverts cleanly without burning forwarded gas; `value = 0` returns 1.
        vm.deal(address(this), 1 ether);
        (bool okZero, bytes memory outZero) = address(standalone).call{value: 0}(validCd);
        assertTrue(okZero && outZero.length == 32 && abi.decode(outZero, (uint256)) == 1, "zero value call");
        uint256 limit = 100_000;
        bool okOne;
        uint256 beforeGas;
        uint256 afterGas;
        uint256 retSize;
        assembly ("memory-safe") {
            let ptr := add(validCd, 0x20)
            let len := mload(validCd)
            beforeGas := gas()
            okOne := call(limit, target, 1, ptr, len, 0, 0)
            afterGas := gas()
            retSize := returndatasize()
        }
        uint256 spent = beforeGas - afterGas;
        Vm.Gas memory gOne = vm.lastFrameGas();
        assertFalse(okOne, "non-zero callvalue must revert");
        assertEq(retSize, 0, "non-zero callvalue must revert empty");
        assertTrue(
            gOne.gasRemaining > 0 && spent <= gOne.gasTotalUsed + fundedRevertOverhead,
            "non-zero callvalue must revert cleanly, not halt"
        );
    }

    function assertDirtyPaddingRangeReverts(
        bytes memory validCd,
        uint256 from,
        uint256 to,
        string memory label
    ) internal view {
        bytes memory cd = bytes.concat(validCd);
        for (uint256 pos = from; pos < to; pos++) {
            for (uint8 bit; bit < 8; bit++) {
                cd[pos] = bytes1(uint8(1 << bit));
                assertRevertsEmpty(cd, label);
            }
            cd[pos] = 0x00;
        }
    }

    function assertRevertsEmpty(bytes memory cd, string memory label) internal view {
        uint256 limit = 100_000;
        address target = address(standalone);
        // Warm standalone before measuring so cold access (2,600 gas) cannot skew the first call.
        assembly ("memory-safe") {
            pop(staticcall(limit, target, 0, 0, 0, 0))
        }
        bool ok;
        uint256 beforeGas;
        uint256 afterGas;
        uint256 retSize;
        assembly ("memory-safe") {
            let ptr := add(cd, 0x20)
            let len := mload(cd)
            beforeGas := gas()
            ok := staticcall(limit, target, ptr, len, 0, 0)
            afterGas := gas()
            retSize := returndatasize()
        }
        uint256 spent = beforeGas - afterGas;
        Vm.Gas memory g = vm.lastFrameGas();
        assertFalse(ok, label);
        assertEq(retSize, 0, label);
        assertTrue(g.gasRemaining > 0 && spent <= g.gasTotalUsed + staticRevertOverhead, label);
    }

    function assertReturnsWord(bytes memory cd, uint256 expected, string memory label) internal view {
        (bool ok, bytes memory out) = address(standalone).staticcall(cd);
        assertTrue(ok, label);
        assertEq(out, abi.encode(expected), label);
    }

    function writeWord(bytes memory data, uint256 offset, uint256 value) internal pure {
        assembly ("memory-safe") {
            mstore(add(add(data, 0x20), offset), value)
        }
    }

    // --- Solidity library (`LeanXmss`) differential & codehash matrix ------------------------

    function test_LibraryDifferentialMatrix() public {
        string[4] memory paths = [
            "verify/known_answer/verify_valid",
            "verify/known_answer/verify_reject_digit_sum_159",
            "verify/known_answer/verify_reject_last_path_node",
            "verify/length/without_last_byte"
        ];
        assertTrue(libCaller.checkValid(address(standalone)));
        assertEq(libCaller.requireValid(address(standalone)), address(standalone));

        for (uint256 i; i < paths.length; i++) {
            LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(paths[i]);
            (bytes20 root, bytes20 param, bytes32 m0, bytes8 m1) = unpackFields(c);
            assertEq(
                libCaller.callVerify(standalone, root, param, c.leafIndex, m0, m1, c.signature),
                c.output,
                paths[i]
            );
            assertEq(
                libCaller.callVerifyMemory(standalone, root, param, c.leafIndex, m0, m1, c.signature),
                c.output,
                paths[i]
            );
            assertEq(
                libCaller.callVerifyChecked(address(standalone), root, param, c.leafIndex, m0, m1, c.signature),
                c.output,
                paths[i]
            );
        }

        address eoa = address(0xdeadbeef);
        address stopContract = address(0xcafe0001);
        vm.etch(stopContract, hex"00");
        address mutated = address(0xcafe0002);
        bytes memory badRt = bytes.concat(address(standalone).code);
        badRt[badRt.length - 1] ^= 0x01;
        vm.etch(mutated, badRt);

        LeanXmssVectors.VerifyCase memory kat =
            LeanXmssVectors.load("verify/known_answer/verify_valid");
        (bytes20 kRoot, bytes20 kParam, bytes32 kM0, bytes8 kM1) = unpackFields(kat);

        address[3] memory badAddrs = [eoa, stopContract, mutated];
        for (uint256 i; i < badAddrs.length; i++) {
            assertFalse(libCaller.checkValid(badAddrs[i]));
            vm.expectRevert(
                abi.encodeWithSelector(
                    LeanXmss.InvalidVerifierCodehash.selector,
                    badAddrs[i],
                    badAddrs[i].codehash,
                    LeanXmss.RUNTIME_CODEHASH
                )
            );
            libCaller.callVerifyChecked(badAddrs[i], kRoot, kParam, kat.leafIndex, kM0, kM1, kat.signature);
        }

        LeanXmssVectors.VerifyCase memory rej =
            LeanXmssVectors.load("verify/known_answer/verify_reject_last_path_node");
        (bytes20 rRoot, bytes20 rParam, bytes32 rM0, bytes8 rM1) = unpackFields(rej);
        (bool first, bool second) = libCaller.verifyTwoAfterAlloc(
            standalone,
            [kRoot, rRoot],
            [kParam, rParam],
            [kat.leafIndex, rej.leafIndex],
            [kM0, rM0],
            [kM1, rM1],
            [kat.signature, rej.signature],
            256
        );
        assertTrue(first, "first back-to-back call");
        assertFalse(second, "second back-to-back call");
    }

    function unpackFields(LeanXmssVectors.VerifyCase memory c)
        internal
        pure
        returns (bytes20 root, bytes20 param, bytes32 m0, bytes8 m1)
    {
        root = LeanXmssBuilder.rootOf(c.publicKey);
        param = LeanXmssBuilder.parameterOf(c.publicKey);
        bytes memory msgBytes = c.message;
        assembly ("memory-safe") {
            m0 := mload(add(msgBytes, 0x20))
            m1 := mload(add(msgBytes, 0x40))
        }
    }

    // --- Changed bits, swapped parts, and differential fuzzing -------------------------------
    // Note: Forge 1.9.0 only applies inline `forge-config` directives declared directly on the
    // concrete test contract (inherited directives on abstract parents are ignored).

    function table_RejectsEveryChangedBit(uint256 validCase) public view {
        assertEq(checkChangedBits(validPaths[validCase], true), BITS);
    }

    function table_RejectsEverySwappedPart(uint256 validCase) public view {
        assertEq(checkSwappedParts(validPaths[validCase], true), PARTS * (PARTS - 1) / 2);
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
