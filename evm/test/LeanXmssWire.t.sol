// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {ILeanXmss} from "../src/ILeanXmss.sol";
import {ReplayRunner} from "./helpers/ReplayRunner.sol";
import {VmLib} from "./helpers/Vm.sol";

/// @notice Wire-level ABI conformance, fast-path / slow-path transitions, single & simultaneous
///         dirty padding guards, length sweeps, funded value calls, CallRecorder self-checks,
///         and low-gas / EIP-150 / OOG safety for the 908-byte `verify(bytes,bytes,bytes)` runtime.
contract LeanXmssWireTest is ReplayRunner {
    ILeanXmss internal verifier;
    bytes internal validCd;
    bytes internal codewordRejCd;
    bytes internal rootRejCd;
    bytes internal wrongLenCd;

    function setUp() public {
        initControls();
        verifier = deployVerifier();
        ReplayRecord[] memory recs = loadReplayBatch("../vectors/verify/corpus.bin");
        for (uint256 i = 0; i < recs.length; i++) {
            if (validCd.length == 0 && recs[i].expectedOutcome == OUTCOME_TRUE) {
                validCd = recs[i].calldataBytes;
            } else if (codewordRejCd.length == 0 && (recs[i].flags & FLAG_EARLY_EXIT) != 0) {
                codewordRejCd = recs[i].calldataBytes;
            } else if (rootRejCd.length == 0 && (recs[i].flags & FLAG_FULL_PATH) != 0) {
                rootRejCd = recs[i].calldataBytes;
            } else if (
                wrongLenCd.length == 0 && recs[i].expectedOutcome == OUTCOME_FALSE
                    && (recs[i].flags & (FLAG_EARLY_EXIT | FLAG_FULL_PATH)) == 0
            ) {
                wrongLenCd = recs[i].calldataBytes;
            }
            if (validCd.length != 0 && codewordRejCd.length != 0 && rootRejCd.length != 0 && wrongLenCd.length != 0) {
                break;
            }
        }
        require(
            validCd.length == 2596 && codewordRejCd.length == 2596 && rootRejCd.length == 2596 && wrongLenCd.length > 0
                && wrongLenCd.length != 2596,
            "failed to locate wire anchor fixtures"
        );
    }

    function _sliceBytes(bytes memory src, uint256 len) internal pure returns (bytes memory out) {
        out = new bytes(len);
        assembly {
            mcopy(add(out, 32), add(src, 32), len)
        }
    }

    function test_headAndBodyLengthTransitions() public view {
        // Short head: 0, 3, 4, and 99 (0x63) bytes all revert cleanly with empty returndata.
        require(observeStatic(address(verifier), hex"").outcome == OUTCOME_REVERT_EMPTY, "empty cd");
        require(observeStatic(address(verifier), _sliceBytes(validCd, 3)).outcome == OUTCOME_REVERT_EMPTY, "3B cd");
        require(observeStatic(address(verifier), _sliceBytes(validCd, 4)).outcome == OUTCOME_REVERT_EMPTY, "4B cd");
        require(observeStatic(address(verifier), _sliceBytes(validCd, 0x63)).outcome == OUTCOME_REVERT_EMPTY, "99B cd");

        // Exact 100-byte (0x64) head with zero-offset empty args (0, 0, 0) returns false (valid ABI).
        bytes memory zeroOffHead = abi.encodeWithSelector(verifier.verify.selector, uint256(0), uint256(0), uint256(0));
        require(zeroOffHead.length == 0x64, "zeroOffHead len");
        require(observeStatic(address(verifier), zeroOffHead).outcome == OUTCOME_FALSE, "zero-offset head != false");

        // Exact 2587 / 2588 / 2589..2596 / 2597+ body and padding transitions.
        require(
            observeStatic(address(verifier), _sliceBytes(validCd, 2587)).outcome == OUTCOME_REVERT_EMPTY,
            "2587B truncated body did not revert"
        );
        bytes memory unpadded = _sliceBytes(validCd, 2588);
        require(observeStatic(address(verifier), unpadded).outcome == OUTCOME_TRUE, "2588B unpadded rejected");

        // Partial padding (2589..2595): all-zero accepted, any nonzero byte reverts.
        for (uint256 pad = 1; pad <= 7; pad++) {
            bytes memory zPad = bytes.concat(unpadded, new bytes(pad));
            require(observeStatic(address(verifier), zPad).outcome == OUTCOME_TRUE, "zero partial pad rejected");
            zPad[2588 + pad - 1] = 0x01;
            require(
                observeStatic(address(verifier), zPad).outcome == OUTCOME_REVERT_EMPTY,
                "dirty partial pad did not revert"
            );
        }

        // Trailing arbitrary bytes past canonical 2596B preserve Boolean outcome on both valid and invalid fixtures.
        bytes memory garbage = hex"deadbeefcafebabe0102030405060708";
        require(
            observeStatic(address(verifier), bytes.concat(validCd, garbage)).outcome == OUTCOME_TRUE,
            "trailing garbage broke valid"
        );
        require(
            observeStatic(address(verifier), bytes.concat(rootRejCd, garbage)).outcome == OUTCOME_FALSE,
            "trailing garbage broke invalid"
        );
    }

    function test_selectorOffsetAndOverflowGuards() public view {
        // Flip every one of the 32 selector bits.
        bytes memory cd = bytes.concat(validCd);
        for (uint256 bit = 0; bit < 32; bit++) {
            uint256 byteIdx = bit / 8;
            bytes1 mask = bytes1(uint8(1 << (bit % 8)));
            cd[byteIdx] ^= mask;
            require(observeStatic(address(verifier), cd).outcome == OUTCOME_REVERT_EMPTY, "bad selector did not revert");
            cd[byteIdx] ^= mask;
        }

        // Non-canonical offsets with valid (40, 40, 2264) lengths must revert.
        // Reorder tails (swap pk and msg offsets: 0xc0, 0x60, 0x120) with valid 40/40/2264 lengths.
        bytes memory swappedOff = bytes.concat(validCd);
        assembly {
            mstore(add(swappedOff, 0x24), 0xc0)
            mstore(add(swappedOff, 0x44), 0x60)
        }
        require(
            observeStatic(address(verifier), swappedOff).outcome == OUTCOME_REVERT_EMPTY,
            "reordered pk/msg offsets with valid lengths did not revert"
        );

        // Shift sig offset from 0x120 to 0x140 (inserting a 32-byte gap before sig) with valid lengths -> revert.
        bytes memory shiftedSig =
            bytes.concat(_sliceBytes(validCd, 0x124), new bytes(32), _sliceBytes(validCd, validCd.length));
        // Copy real sig block (from 0x124..0xa24) to 0x144..0xa44 and set sig_off = 0x140.
        shiftedSig = new bytes(validCd.length + 32);
        bytes memory src = validCd;
        assembly {
            mcopy(add(shiftedSig, 32), add(src, 32), 0x124)
            mcopy(add(shiftedSig, add(32, 0x144)), add(src, add(32, 0x124)), sub(mload(src), 0x124))
            mstore(add(shiftedSig, 0x64), 0x140)
        }
        require(
            observeStatic(address(verifier), shiftedSig).outcome == OUTCOME_REVERT_EMPTY,
            "shifted sig offset with valid lengths did not revert"
        );

        // Same non-canonical offsets, but with sig_len = 2263 (wrong length, valid ABI) -> returns false!
        assembly {
            mstore(add(shiftedSig, add(32, 0x144)), 2263)
        }
        require(
            observeStatic(address(verifier), shiftedSig).outcome == OUTCOME_FALSE,
            "non-canonical offset with wrong sig_len should return false"
        );

        // Out-of-bounds offsets in @slow_validate for all 3 args.
        {
            uint256[3] memory offSlots = [uint256(0x24), 0x44, 0x64];
            uint256[4] memory badOffs = [uint256(2596 - 0x23), 2596, 1 << 64, type(uint256).max];
            for (uint256 s = 0; s < 3; s++) {
                uint256 slot = offSlots[s];
                uint256 origOff;
                assembly {
                    origOff := mload(add(cd, slot))
                }
                for (uint256 i = 0; i < badOffs.length; i++) {
                    uint256 bo = badOffs[i];
                    assembly {
                        mstore(add(cd, slot), bo)
                    }
                    require(
                        observeStatic(address(verifier), cd).outcome == OUTCOME_REVERT_EMPTY,
                        "out-of-bounds arg offset did not revert"
                    );
                }
                assembly {
                    mstore(add(cd, slot), origOff)
                }
            }
        }

        // Overflowing / truncated declared lengths for pk (0x64), msg (0xc4), sig (0x124).
        {
            uint256[3] memory lenSlots = [uint256(0x84), 0xe4, 0x144]; // +0x20 bytes header
            uint256[3] memory maxAvail = [uint256(2596 - 0x84), 2596 - 0x0e4, 2596 - 0x144];
            for (uint256 s = 0; s < 3; s++) {
                uint256 slot = lenSlots[s];
                uint256 origLen;
                assembly {
                    origLen := mload(add(cd, slot))
                }
                uint256[3] memory badLens = [maxAvail[s] + 1, uint256(1 << 64), type(uint256).max];
                for (uint256 i = 0; i < badLens.length; i++) {
                    uint256 bl = badLens[i];
                    assembly {
                        mstore(add(cd, slot), bl)
                    }
                    require(
                        observeStatic(address(verifier), cd).outcome == OUTCOME_REVERT_EMPTY,
                        "overflowing/truncated arg len did not revert"
                    );
                }
                assembly {
                    mstore(add(cd, slot), origLen)
                }
            }
        }
    }

    function test_singleAndSimultaneousDirtyPaddingBits() public view {
        bytes memory cd = bytes.concat(validCd);

        // 1. Every individual dirty padding bit of pk (0xac..0xc3 = 192 bits),
        //    message (0x10c..0x123 = 192 bits), and sig (0xa1c..0xa23 = 64 bits).
        for (uint256 b = 0; b < 24; b++) {
            for (uint256 bit = 0; bit < 8; bit++) {
                bytes1 mask = bytes1(uint8(1 << bit));
                cd[0xac + b] = mask;
                require(observeStatic(address(verifier), cd).outcome == OUTCOME_REVERT_EMPTY, "pk dirty pad");
                cd[0xac + b] = 0;

                cd[0x10c + b] = mask;
                require(observeStatic(address(verifier), cd).outcome == OUTCOME_REVERT_EMPTY, "msg dirty pad");
                cd[0x10c + b] = 0;
            }
        }
        for (uint256 b = 0; b < 8; b++) {
            for (uint256 bit = 0; bit < 8; bit++) {
                bytes1 mask = bytes1(uint8(1 << bit));
                cd[0xa1c + b] = mask;
                require(observeStatic(address(verifier), cd).outcome == OUTCOME_REVERT_EMPTY, "sig dirty pad");
                cd[0xa1c + b] = 0;
            }
        }

        // 2. Simultaneous multi-field dirty pairs with identical projected bits (kills OR -> XOR
        //    across every fast-path guard in main.eas).
        // Pair A: pk_pad (0xc3 |= 1 -> bit 0) + msg_pad (0x123 |= 1 -> bit 0)
        cd[0xc3] = 0x01;
        cd[0x123] = 0x01;
        require(observeStatic(address(verifier), cd).outcome == OUTCOME_REVERT_EMPTY, "pk+msg dirty pair");
        cd[0xc3] = 0;
        cd[0x123] = 0;

        // Pair B: msg_pad (0x123 |= 1 -> bit 0) + sig_pad (0xa23 |= 1 -> bit 0)
        cd[0x123] = 0x01;
        cd[0xa23] = 0x01;
        require(observeStatic(address(verifier), cd).outcome == OUTCOME_REVERT_EMPTY, "msg+sig dirty pair");
        cd[0x123] = 0;
        cd[0xa23] = 0;

        // Pair C: pk_pad (0xc3 |= 1 -> bit 0) + sig_pad (0xa23 |= 1 -> bit 0)
        cd[0xc3] = 0x01;
        cd[0xa23] = 0x01;
        require(observeStatic(address(verifier), cd).outcome == OUTCOME_REVERT_EMPTY, "pk+sig dirty pair");
        cd[0xc3] = 0;
        cd[0xa23] = 0;

        // Pair D: pk_off ^ 0x20 + msg_off ^ 0x20 (both XOR to 0x20)
        assembly {
            mstore(add(cd, 0x24), xor(0x60, 0x20))
            mstore(add(cd, 0x44), xor(0xc0, 0x20))
        }
        require(observeStatic(address(verifier), cd).outcome == OUTCOME_REVERT_EMPTY, "pk_off+msg_off pair");
        assembly {
            mstore(add(cd, 0x24), 0x60)
            mstore(add(cd, 0x44), 0xc0)
        }

        // Pair E: msg_off ^ 0x20 + sig_off ^ 0x20
        assembly {
            mstore(add(cd, 0x44), xor(0xc0, 0x20))
            mstore(add(cd, 0x64), xor(0x120, 0x20))
        }
        require(observeStatic(address(verifier), cd).outcome == OUTCOME_REVERT_EMPTY, "msg_off+sig_off pair");
    }

    function test_signatureLengthSweepAnd16BitWraparound() public view {
        // Build a reusable canonical prefix (0x00..0x144) + 2400B signature buffer with valid 2264B prefix.
        bytes memory validLocal = validCd;
        bytes memory buf = new bytes(0x144 + 2400);
        assembly {
            mcopy(add(buf, 32), add(validLocal, 32), 2588)
        }

        // Sweep every signature length 0..2400 except 2264 -> all must return OUTCOME_FALSE.
        for (uint256 len = 0; len <= 2400; len++) {
            if (len == 2264) continue;
            uint256 totalLen = 0x144 + len;
            assembly {
                mstore(add(buf, 0x144), len)
                mstore(buf, totalLen)
            }
            require(
                observeStatic(address(verifier), buf).outcome == OUTCOME_FALSE,
                string.concat("wrong sig length accepted/reverted: ", VmLib.vm.toString(len))
            );
        }
        assembly {
            mstore(buf, add(0x144, 2400))
        }

        // 8-bit (+256) and 16-bit (+65536) length wraparound tests.
        uint256[2] memory wrapLens = [uint256(2264 + 256), 2264 + 65536];
        for (uint256 i = 0; i < wrapLens.length; i++) {
            uint256 len = wrapLens[i];
            bytes memory big = new bytes(0x144 + len);
            assembly {
                mcopy(add(big, 32), add(validLocal, 32), 2588)
                mstore(add(big, 0x144), len)
            }
            require(
                observeStatic(address(verifier), big).outcome == OUTCOME_FALSE,
                string.concat("wraparound sig length failed: ", VmLib.vm.toString(len))
            );
        }
    }

    function test_fundedNonZeroCallvalueReverts() public {
        VmLib.vm.deal(address(this), 10 ether);
        uint256[2] memory values = [uint256(1), 1 ether];
        for (uint256 i = 0; i < values.length; i++) {
            CallObs memory obs = observeValueCall(address(verifier), validCd, values[i], DEFAULT_STIPEND);
            require(obs.outcome == OUTCOME_REVERT_EMPTY, "nonzero callvalue did not revert cleanly");
        }
    }

    function test_callRecorderClassificationSelfCheck() public {
        // Verify CallRecorder itself distinguishes low-stipend (100 gas) empty REVERT, nonempty REVERT,
        // INVALID, and OOG loop without misclassifying a clean 4-gas REVERT as HALT_OOG.
        address emptyRev = deployRaw(hex"6003600a5f3960035ff35f5ffd");
        address nonemptyRev = deployRaw(hex"6004600a5f3960045ff360205ffd");
        address invalidOp = deployRaw(hex"6001600a5f3960015ff3fe");
        address oogLoop = deployRaw(hex"6003600a5f3960035ff35b5f56");

        CallObs memory obsEmpty = observeStatic(emptyRev, hex"", 100);
        require(obsEmpty.outcome == OUTCOME_REVERT_EMPTY, "100-gas empty revert misclassified");
        require(obsEmpty.childGas < 100, "unexpected child gas for empty revert");

        CallObs memory obsNonempty = observeStatic(nonemptyRev, hex"", 100);
        require(
            obsNonempty.outcome == OUTCOME_OTHER && obsNonempty.returndataSize == 32, "nonempty revert misclassified"
        );

        CallObs memory obsInv = observeStatic(invalidOp, hex"", 100);
        require(obsInv.outcome == OUTCOME_HALT_OOG, "INVALID not classified as HALT_OOG");

        CallObs memory obsOog = observeStatic(oogLoop, hex"", 100);
        require(obsOog.outcome == OUTCOME_HALT_OOG, "OOG loop not classified as HALT_OOG");
    }

    /// @notice Helper whose `STATICCALL(gas(), verifier, ...)` forwards `63/64` of its remaining parent
    ///         frame gas (with memory already expanded and `verifier` warmed), returning exact `gBefore` and `gAfter`.
    function eip150CallSiteProbe(address target, bytes calldata cd)
        external
        view
        returns (bool ok, uint256 gBefore, uint256 gAfter)
    {
        bytes memory mem = cd;
        uint256 rdSize;
        bytes32 word0;
        assembly {
            pop(extcodehash(target))
            let ptr := add(mem, 32)
            let len := mload(mem)
            mstore(0, 0x2222222222222222222222222222222222222222222222222222222222222222)
            gBefore := gas()
            ok := staticcall(gas(), target, ptr, len, 0, 32)
            gAfter := gas()
            rdSize := returndatasize()
            word0 := mload(0)
        }
        ok = ok && rdSize == 32 && word0 == bytes32(uint256(1));
    }

    function test_lowGasAndOogSafety() public view {
        // Measure exact warm child cost of validCd.
        CallObs memory full = observeStatic(address(verifier), validCd);
        require(full.outcome == OUTCOME_TRUE, "valid anchor failed");
        uint256 childCost = full.childGas;
        require(childCost > 18_000 && childCost <= WORST_CASE_WARM_GAS - 100, "unexpected valid child gas");

        // Stipends below childCost must never return canonical true; childCost itself must succeed.
        uint256[8] memory below = [uint256(0), 100, 500, 1_000, 5_000, 15_000, childCost - 10, childCost - 1];
        for (uint256 i = 0; i < below.length; i++) {
            CallObs memory obs = observeStatic(address(verifier), validCd, below[i]);
            require(obs.outcome != OUTCOME_TRUE, "underfunded valid call returned true");
        }
        require(
            observeStatic(address(verifier), validCd, childCost).outcome == OUTCOME_TRUE,
            "exact childCost stipend failed on valid call"
        );

        // Actual EIP-150 63/64 parent-frame call-site boundary test.
        uint256 calibBudget = 100_000;
        (bool calibOk, uint256 calibBefore,) = this.eip150CallSiteProbe{gas: calibBudget}(address(verifier), validCd);
        require(calibOk, "EIP-150 probe calibration failed");
        uint256 setupOverhead = calibBudget - calibBefore;
        (, uint256 emptyBefore, uint256 emptyAfter) = this.eip150CallSiteProbe{gas: calibBudget}(emptyStop, validCd);
        uint256 callSiteBase = emptyBefore - emptyAfter;

        uint256 minRemaining = childCost;
        while (minRemaining - (minRemaining / 64) < childCost) {
            minRemaining++;
        }
        uint256 exactSiteGas = callSiteBase + minRemaining;
        (bool okJustUnder, uint256 gUnder,) =
            this.eip150CallSiteProbe{gas: setupOverhead + exactSiteGas - 20}(address(verifier), validCd);
        require(!okJustUnder && gUnder < exactSiteGas, "underfunded EIP-150 parent frame succeeded");

        (bool okExact, uint256 gExact,) =
            this.eip150CallSiteProbe{gas: setupOverhead + exactSiteGas + 12}(address(verifier), validCd);
        require(okExact && gExact <= exactSiteGas + 12, "exact EIP-150 parent frame failed");

        // Invalid fixtures (codeword reject, root reject, wrong length) must NEVER yield canonical true
        // at ANY stipend from 0..25,000.
        for (uint256 g = 0; g <= 25_000; g += 250) {
            require(
                observeStatic(address(verifier), codewordRejCd, g).outcome != OUTCOME_TRUE,
                "codeword reject returned true under low gas"
            );
            require(
                observeStatic(address(verifier), rootRejCd, g).outcome != OUTCOME_TRUE,
                "root reject returned true under low gas"
            );
            require(
                observeStatic(address(verifier), wrongLenCd, g).outcome != OUTCOME_TRUE,
                "wrong-length reject returned true under low gas"
            );
        }
        for (uint256 g = 100; g <= 400; g += 5) {
            require(observeStatic(address(verifier), wrongLenCd, g).outcome != OUTCOME_TRUE, "wrong-len fine sweep");
        }
        for (uint256 g = 450; g <= 750; g += 5) {
            require(observeStatic(address(verifier), codewordRejCd, g).outcome != OUTCOME_TRUE, "codeword fine sweep");
        }
        for (uint256 g = 19_500; g <= 20_200; g += 5) {
            require(observeStatic(address(verifier), rootRejCd, g).outcome != OUTCOME_TRUE, "root fine sweep");
        }
    }
}
