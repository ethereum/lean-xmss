// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {ILeanXmss} from "../src/ILeanXmss.sol";
import {CallRecorder} from "./helpers/CallRecorder.sol";
import {VmLib} from "./helpers/Vm.sol";

/// @notice Exercises the ACTUAL assembled instruction slices of `evm/bytecode/leanxmss.hex`
///         verbatim at their original PCs (zero copied Yul or reassembled fragments):
///         1. Digit-sum reduction (`0x0c6..0x11b`) and codeword check (`0x0c6..0x122` + `0x380`)
///            across all 241 attainable totals (0..240, including rare 32/176/224), single-digit
///            ±1 perturbations for all 80 digits, all-constant digests, and dirty low 96-bit tails.
///         2. Buffer init + `threes` + all 4 unrolled `%chain(0..3)` dispatch blocks (`0x123..0x29f`)
///            across all 256 digest byte values (`0x00..0xff`), verifying adjacent 3s and every
///            lane mask against a scalar reference.
contract LeanXmssSlicesTest is CallRecorder {
    address internal constant SUM_SLICE_ADDR = address(uint160(uint256(keccak256("slice:sum"))));
    address internal constant CHECK_SLICE_ADDR = address(uint160(uint256(keccak256("slice:check"))));
    address internal constant LANE_SLICE_ADDR = address(uint160(uint256(keccak256("slice:lane"))));

    // Exact PCs inside 908-byte `evm/bytecode/leanxmss.hex` (verified by sentinel checks below).
    uint256 internal constant PC_DIGEST_KECCAK = 0x0c5;
    uint256 internal constant PC_TARGET_PUSH = 0x11c;
    uint256 internal constant PC_AFTER_CODEWORD = 0x123;
    uint256 internal constant PC_AFTER_CHAIN3 = 0x2a0;
    uint256 internal constant PC_RET_FALSE = 0x380;

    bytes internal runtime;

    function setUp() public {
        initControls();
        ILeanXmss v = deployVerifier();
        runtime = address(v).code;
        require(runtime.length == 908, "unexpected runtime length; update slice PCs");

        // Sentinel assertions so any layout change in main.eas fails loudly.
        require(runtime[PC_DIGEST_KECCAK] == 0x20, "expected KECCAK256 at 0x0c5");
        require(runtime[PC_DIGEST_KECCAK + 1] == 0x80, "expected DUP1 at 0x0c6");
        require(runtime[PC_TARGET_PUSH - 1] == 0x1a, "expected BYTE at 0x11b");
        require(runtime[PC_TARGET_PUSH] == 0x60 && runtime[PC_TARGET_PUSH + 1] == 0xa0, "expected PUSH1 0xa0 at 0x11c");
        require(runtime[PC_TARGET_PUSH + 2] == 0x18, "expected XOR at 0x11e");
        require(runtime[PC_AFTER_CODEWORD - 1] == 0x57, "expected JUMPI at 0x122");
        require(runtime[PC_AFTER_CHAIN3] == 0x91 && runtime[PC_AFTER_CHAIN3 + 1] == 0x50, "expected SWAP2 POP at 0x2a0");
        require(runtime[PC_RET_FALSE] == 0x5b, "expected JUMPDEST at return_false 0x380");

        _installSumSlice();
        _installCheckSlice();
        _installLaneSlice();
    }

    /// @dev Preserves verbatim bytes `0x0c6..0x11b` at their exact PCs; returns numeric `sum`.
    function _installSumSlice() internal {
        bytes memory code = bytes.concat(runtime);
        // Entry at 0x00: PUSH0 CALLDATALOAD PUSH1 0xc5 JUMP (5 bytes)
        bytes memory entry = hex"5f3560c556";
        for (uint256 i = 0; i < entry.length; i++) {
            code[i] = entry[i];
        }
        code[PC_DIGEST_KECCAK] = 0x5b; // JUMPDEST at 0x0c5
        // Epilogue at 0x11c (6 bytes): PUSH0 MSTORE PUSH1 32 PUSH0 RETURN
        bytes memory epilogue = hex"5f5260205ff3";
        for (uint256 i = 0; i < epilogue.length; i++) {
            code[PC_TARGET_PUSH + i] = epilogue[i];
        }
        VmLib.vm.etch(SUM_SLICE_ADDR, code);
    }

    /// @dev Preserves verbatim bytes `0x0c6..0x122` AND `0x380..0x387` (`return_false`) at exact PCs.
    function _installCheckSlice() internal {
        bytes memory code = bytes.concat(runtime);
        bytes memory entry = hex"5f3560c556";
        for (uint256 i = 0; i < entry.length; i++) {
            code[i] = entry[i];
        }
        code[PC_DIGEST_KECCAK] = 0x5b; // JUMPDEST at 0x0c5
        // Fallthrough at 0x123 (8 bytes): PUSH1 1 PUSH0 MSTORE PUSH1 32 PUSH0 RETURN
        bytes memory retTrue = hex"60015f5260205ff3";
        for (uint256 i = 0; i < retTrue.length; i++) {
            code[PC_AFTER_CODEWORD + i] = retTrue[i];
        }
        VmLib.vm.etch(CHECK_SLICE_ADDR, code);
    }

    /// @dev Preserves verbatim bytes `0x123..0x29f` (buffer init + pass0 + threes + %chain(0..3))
    ///      at their exact PCs so every internal JUMPI target (from1, from2, end) is untouched.
    ///      Calldata layout:
    ///        0x00..0x20: P (left-aligned bytes20)
    ///        0x20..0x40: e (uint32 right-aligned)
    ///        0x40..0x60: digest (top byte is test byte d in 0..255)
    ///        0x15c..0x1ac: four 20-byte chain start values v0 || v1 || v2 || v3 (CD_SIG + SIG_VALUES)
    function _installLaneSlice() internal {
        bytes memory code = bytes.concat(runtime);
        // Entry at 0x00: load [digest, e, P], jump to JUMPDEST at 0x122 -> falls into 0x123.
        // PUSH0 CALLDATALOAD (P) | PUSH1 0x20 CALLDATALOAD (e) | PUSH1 0x40 CALLDATALOAD (digest) | PUSH2 0x0122 JUMP
        bytes memory entry = hex"5f3560203560403561012256";
        for (uint256 i = 0; i < entry.length; i++) {
            code[i] = entry[i];
        }
        code[PC_AFTER_CODEWORD - 1] = 0x5b; // JUMPDEST at 0x122 -> 0x123
        // Epilogue at 0x2a0 (6 bytes): PUSH1 80 PUSH2 0x011a RETURN (returns 4 x 20B chain ends at MEM_ENDS)
        bytes memory epilogue = hex"605061011af3";
        for (uint256 i = 0; i < epilogue.length; i++) {
            code[PC_AFTER_CHAIN3 + i] = epilogue[i];
        }
        VmLib.vm.etch(LANE_SLICE_ADDR, code);
    }

    function _plainSum(uint256 d) internal pure returns (uint256 total) {
        for (uint256 i = 0; i < 80; i++) {
            total += (d >> (254 - 2 * i)) & 3;
        }
    }

    function _packDigits(uint8[80] memory ds, uint96 tail) internal pure returns (uint256 w) {
        for (uint256 i = 0; i < 80; i++) {
            w |= uint256(ds[i]) << (254 - 2 * i);
        }
        w |= uint256(tail);
    }

    function _placeOf(uint256 order, uint256 k) internal pure returns (uint256) {
        if (order == 0) return k;
        if (order == 1) return 79 - k;
        // gcd(37, 80) == 1 and gcd(7, 80) == 1
        return order == 2 ? (37 * k + 11) % 80 : (7 * k) % 80;
    }

    function _checkDigestWord(uint256 w) internal view {
        uint256 want = _plainSum(w);
        bytes memory cd = abi.encodePacked(bytes32(w));

        (bool okSum, bytes memory outSum) = SUM_SLICE_ADDR.staticcall(cd);
        require(okSum && outSum.length == 32, "sum slice failed");
        uint256 gotSum = uint256(bytes32(outSum));
        require(gotSum == want, "assembled digit-sum slice disagreed with scalar sum");

        CallObs memory obs = observeStatic(CHECK_SLICE_ADDR, cd);
        uint8 wantOutcome = want == 160 ? OUTCOME_TRUE : OUTCOME_FALSE;
        require(obs.outcome == wantOutcome, "assembled codeword check disagreed with scalar sum == 160");
    }

    /// @notice Tests the verbatim assembled digit-sum + codeword-check bytes across all 241 totals
    ///         (0..240, explicitly covering rare 32, 176, 224), all 80 single-digit ±1 perturbations,
    ///         constant-digit words, and dirty low 96-bit tails.
    function test_assembledDigitSumAndCodewordSlice() public view {
        uint96[3] memory tails = [uint96(0), type(uint96).max, uint96(uint256(keccak256("tail")))];

        // 1. All 241 attainable totals (0..240) in 4 orders x 2 shapes (filled & spread), rotating across 3 dirty tails.
        for (uint256 total = 0; total <= 240; total++) {
            for (uint256 order = 0; order < 4; order++) {
                uint8[80] memory filled;
                uint8[80] memory spread;
                for (uint256 k = 0; k < total; k++) {
                    filled[_placeOf(order, k / 3)]++;
                    spread[_placeOf(order, k % 80)]++;
                }
                uint96 tail = tails[(total + order) % 3];
                _checkDigestWord(_packDigits(filled, tail));
                _checkDigestWord(_packDigits(spread, tail));
            }
        }

        // 2. Every single digit i in 0..79 at every value 0..3 inside a sum-160 codeword,
        //    plus perturbed by +1 and -1 (catches any omitted or double-counted digit).
        for (uint256 i = 0; i < 80; i++) {
            for (uint8 val = 0; val < 4; val++) {
                uint8[80] memory ds;
                ds[i] = val;
                uint256 left = 160 - val;
                for (uint256 k = 1; left > 0; k++) {
                    uint8 take = left >= 3 ? 3 : uint8(left);
                    ds[(i + k) % 80] = take;
                    left -= take;
                }
                uint96 tail = tails[(i + val) % 3];
                _checkDigestWord(_packDigits(ds, tail));
                if (val < 3) {
                    ds[i] = val + 1;
                    _checkDigestWord(_packDigits(ds, tail));
                }
                if (val > 0) {
                    ds[i] = val - 1;
                    _checkDigestWord(_packDigits(ds, tail));
                }
            }
        }

        // 3. All-0, all-1, all-2, all-3 digests x all 3 tails + 512 pseudo-random hashes.
        for (uint8 v = 0; v < 4; v++) {
            uint8[80] memory ds;
            for (uint256 i = 0; i < 80; i++) {
                ds[i] = v;
            }
            for (uint256 t = 0; t < 3; t++) {
                _checkDigestWord(_packDigits(ds, tails[t]));
            }
        }
        for (uint256 i = 0; i < 512; i++) {
            _checkDigestWord(uint256(keccak256(abi.encode("slice-rand", i))));
        }
    }

    function _scalarChainEnd(bytes20 P, uint32 e, uint32 chainIdx, bytes20 startVal, uint256 digit)
        internal
        pure
        returns (bytes20 cur)
    {
        cur = startVal;
        for (uint256 pos = digit; pos < 3; pos++) {
            bytes memory pre = abi.encodePacked(
                P,
                bytes1(0),
                bytes8(0),
                bytes1(0), // CHAIN = 0
                bytes4(e),
                bytes4(chainIdx),
                bytes4(uint32(pos)),
                cur
            );
            cur = bytes20(keccak256(pre));
        }
    }

    /// @notice Tests the verbatim assembled buffer-init + `threes` + 4-lane `%chain(0..3)` dispatch
    ///         (`0x123..0x29f`) across ALL 256 digest byte values (`0x00..0xff`) on a mixed leaf index
    ///         spanning both halves of the 16-bit `e` split (`0x89abcdef`), verifying all four 20-byte
    ///         chain endpoints against an independent scalar reference (each step carries a distinct
    ///         `pos` domain separator `0/1/2`, so endpoint equality verifies exact step counts `3 - d_k`).
    function test_assembledFourLaneDispatchAll256Bytes() public view {
        bytes20 P = bytes20(keccak256("lane-slice-P"));
        uint32 e = 0x89abcdef;
        bytes20[4] memory starts =
            [bytes20(keccak256("v0")), bytes20(keccak256("v1")), bytes20(keccak256("v2")), bytes20(keccak256("v3"))];

        // Build calldata buffer: 0x00=P, 0x20=e, 0x40=digest, 0x15c..0x1ac=v0||v1||v2||v3.
        bytes memory cd = new bytes(0x1ac);
        {
            bytes32 pWord = bytes32(P);
            bytes32 eWord = bytes32(uint256(e));
            bytes memory vals = abi.encodePacked(starts[0], starts[1], starts[2], starts[3]);
            assembly {
                mstore(add(cd, 0x20), pWord)
                mstore(add(cd, 0x40), eWord)
                mcopy(add(cd, 0x17c), add(vals, 32), 80) // 0x20 + 0x15c = 0x17c
            }
        }

        for (uint256 d = 0; d < 256; d++) {
            assembly {
                mstore(add(cd, 0x60), shl(248, d)) // 0x20 + 0x40 = 0x60
            }
            (bool ok, bytes memory out) = LANE_SLICE_ADDR.staticcall(cd);
            require(ok && out.length == 80, "lane slice execution failed");

            bytes32 expectedHash = keccak256(
                abi.encodePacked(
                    _scalarChainEnd(P, e, 0, starts[0], (d >> 6) & 3),
                    _scalarChainEnd(P, e, 1, starts[1], (d >> 4) & 3),
                    _scalarChainEnd(P, e, 2, starts[2], (d >> 2) & 3),
                    _scalarChainEnd(P, e, 3, starts[3], d & 3)
                )
            );
            require(
                keccak256(out) == expectedHash,
                string.concat("4-lane dispatch mismatch for digest byte ", VmLib.vm.toString(d))
            );
        }
    }
}
