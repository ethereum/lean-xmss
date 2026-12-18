// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {ILeanXmss} from "../src/ILeanXmss.sol";
import {ReplayRunner} from "./helpers/ReplayRunner.sol";
import {VmLib} from "./helpers/Vm.sol";

/// @notice Wire-level ABI conformance, fast-path / slow-path transitions, single & simultaneous
///         dirty padding guards, length sweeps, funded value calls, CallRecorder self-checks,
///         and low-gas / EIP-150 / OOG safety for the 905-byte `verify(bytes,bytes,bytes)` runtime.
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
        validCd = findRecord(recs, "valid/leaf_01020304").calldataBytes;
        codewordRejCd = findFirstByPath(recs, OUTCOME_FALSE, PATH_EARLY_EXIT);
        rootRejCd = findFirstByPath(recs, OUTCOME_FALSE, PATH_FULL_PATH);
        wrongLenCd = findFirstByPath(recs, OUTCOME_FALSE, PATH_ANY);
        require(
            validCd.length == 2596 && codewordRejCd.length == 2596 && rootRejCd.length == 2596 && wrongLenCd.length > 0
                && wrongLenCd.length != 2596,
            "failed to locate wire anchor fixtures"
        );
    }

    function test_headAndBodyLengthTransitions() public view {
        // Short head: 0, 3, 4, and 99 (0x63) bytes all revert cleanly with empty returndata.
        uint256[4] memory shortLens = [uint256(0), 3, 4, 0x63];
        for (uint256 i = 0; i < shortLens.length; i++) {
            require(
                observeStatic(address(verifier), _slice(validCd, 0, shortLens[i])).outcome == OUTCOME_REVERT_EMPTY,
                "short head did not revert"
            );
        }

        // Exact 100-byte (0x64) head with zero-offset empty args (0, 0, 0) returns false (valid ABI).
        bytes memory zeroOffHead = abi.encodeWithSelector(verifier.verify.selector, uint256(0), uint256(0), uint256(0));
        require(zeroOffHead.length == 0x64, "zeroOffHead len");
        require(observeStatic(address(verifier), zeroOffHead).outcome == OUTCOME_FALSE, "zero-offset head != false");

        // Exact 2587 / 2588 / 2589..2596 / 2597+ body and padding transitions.
        require(
            observeStatic(address(verifier), _slice(validCd, 0, 2587)).outcome == OUTCOME_REVERT_EMPTY,
            "2587B truncated body did not revert"
        );
        bytes memory unpadded = _slice(validCd, 0, 2588);
        require(observeStatic(address(verifier), unpadded).outcome == OUTCOME_REVERT_EMPTY, "missing padding accepted");

        for (uint256 pad = 1; pad <= 7; pad++) {
            bytes memory zPad = bytes.concat(unpadded, new bytes(pad));
            require(observeStatic(address(verifier), zPad).outcome == OUTCOME_REVERT_EMPTY, "partial padding accepted");
            zPad[2588 + pad - 1] = 0x01;
            require(
                observeStatic(address(verifier), zPad).outcome == OUTCOME_REVERT_EMPTY,
                "dirty partial pad did not revert"
            );
        }

        // Extra bytes must revert even for a rejected signature.
        bytes memory garbage = hex"deadbeefcafebabe0102030405060708";
        require(
            observeStatic(address(verifier), bytes.concat(validCd, garbage)).outcome == OUTCOME_REVERT_EMPTY,
            "extra bytes accepted on valid call"
        );
        require(
            observeStatic(address(verifier), bytes.concat(rootRejCd, garbage)).outcome == OUTCOME_REVERT_EMPTY,
            "extra bytes accepted on invalid call"
        );
    }

    function test_selectorOffsetAndOverflowGuards() public view {
        bytes memory cd = bytes.concat(validCd);
        for (uint256 bit = 0; bit < 32; bit++) {
            uint256 byteIdx = bit / 8;
            bytes1 mask = bytes1(uint8(1 << (bit % 8)));
            cd[byteIdx] ^= mask;
            require(observeStatic(address(verifier), cd).outcome == OUTCOME_REVERT_EMPTY, "bad selector did not revert");
            cd[byteIdx] ^= mask;
        }

        // Reordered pk/msg offsets (0xc0, 0x60, 0x120) with valid 40/40/2264 lengths must revert.
        bytes memory swappedOff = bytes.concat(validCd);
        assembly {
            mstore(add(swappedOff, 0x24), 0xc0)
            mstore(add(swappedOff, 0x44), 0x60)
        }
        require(
            observeStatic(address(verifier), swappedOff).outcome == OUTCOME_REVERT_EMPTY,
            "reordered pk/msg offsets with valid lengths did not revert"
        );

        // Shifted sig offset (0x140 instead of 0x120) with valid lengths reverts; with wrong sig_len returns false.
        bytes memory shiftedSig = new bytes(validCd.length + 32);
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
        assembly {
            mstore(add(shiftedSig, add(32, 0x144)), 2263)
        }
        require(
            observeStatic(address(verifier), shiftedSig).outcome == OUTCOME_FALSE,
            "non-canonical offset with wrong sig_len should return false"
        );

        // Mixed case: early wrong pk length (39) + malformed later sig tail must STILL revert (not short-circuit false).
        {
            bytes memory mixedBad = bytes.concat(validCd);
            assembly {
                mstore(add(mixedBad, 0x84), 39) // pk_len = 39 (wrong length)
                mstore(add(mixedBad, 0x144), 2273) // sig_len = 2596 - 0x144 + 1 > avail (malformed tail)
            }
            require(
                observeStatic(address(verifier), mixedBad).outcome == OUTCOME_REVERT_EMPTY,
                "early wrong pk_len masked malformed sig_len"
            );
            assembly {
                mstore(add(mixedBad, 0x144), 2264)
                mstore(add(mixedBad, 0x64), 2596) // sig_off OOB
            }
            require(
                observeStatic(address(verifier), mixedBad).outcome == OUTCOME_REVERT_EMPTY,
                "early wrong pk_len masked OOB sig_off"
            );
        }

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
            uint256[3] memory lenSlots = [uint256(0x84), 0xe4, 0x144];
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

        // 1. Every individual dirty padding bit: pk (0xac..0xc3), msg (0x10c..0x123), sig (0xa1c..0xa23).
        {
            uint256[3] memory padStarts = [uint256(0xac), 0x10c, 0xa1c];
            uint256[3] memory padLens = [uint256(24), 24, 8];
            for (uint256 r = 0; r < 3; r++) {
                for (uint256 b = 0; b < padLens[r]; b++) {
                    for (uint256 bit = 0; bit < 8; bit++) {
                        cd[padStarts[r] + b] = bytes1(uint8(1 << bit));
                        require(observeStatic(address(verifier), cd).outcome == OUTCOME_REVERT_EMPTY, "dirty pad");
                        cd[padStarts[r] + b] = 0;
                    }
                }
            }
        }

        // 2. Simultaneous multi-field dirty pairs with cancelling bits (kills OR -> XOR fast-path guards).
        {
            uint256[3] memory pairA = [uint256(0xc3), 0x123, 0xc3];
            uint256[3] memory pairB = [uint256(0x123), 0xa23, 0xa23];
            for (uint256 i = 0; i < 3; i++) {
                cd[pairA[i]] = 0x01;
                cd[pairB[i]] = 0x01;
                require(observeStatic(address(verifier), cd).outcome == OUTCOME_REVERT_EMPTY, "dirty pad pair");
                cd[pairA[i]] = 0;
                cd[pairB[i]] = 0;
            }
        }

        // Simultaneous offset mismatch pairs: (pk_off, msg_off) and (msg_off, sig_off).
        {
            uint256[2] memory slotA = [uint256(0x24), 0x44];
            uint256[2] memory slotB = [uint256(0x44), 0x64];
            uint256[2] memory origA = [uint256(0x60), 0xc0];
            uint256[2] memory origB = [uint256(0xc0), 0x120];
            for (uint256 i = 0; i < 2; i++) {
                uint256 sa = slotA[i];
                uint256 sb = slotB[i];
                uint256 oa = origA[i];
                uint256 ob = origB[i];
                assembly {
                    mstore(add(cd, sa), xor(oa, 0x20))
                    mstore(add(cd, sb), xor(ob, 0x20))
                }
                require(observeStatic(address(verifier), cd).outcome == OUTCOME_REVERT_EMPTY, "offset pair");
                assembly {
                    mstore(add(cd, sa), oa)
                    mstore(add(cd, sb), ob)
                }
            }
        }
    }

    function test_signatureLengthSweepAnd16BitWraparound() public view {
        bytes memory validLocal = validCd;
        bytes memory buf = new bytes(0x144 + 2400);
        assembly {
            mcopy(add(buf, 32), add(validLocal, 32), 2588)
        }

        // Sweep every signature length 0..2400 except 2264 -> all must return OUTCOME_FALSE.
        for (uint256 len = 0; len <= 2400; len++) {
            if (len == 2264) continue;
            assembly {
                mstore(add(buf, 0x144), len)
            }
            require(
                observeStatic(address(verifier), buf).outcome == OUTCOME_FALSE, "wrong sig len did not return false"
            );
        }

        // 8-bit and 16-bit wraparound lengths (2264 + 256, 2264 + 65536) with real allocated bytes.
        uint256[2] memory wrapLens = [uint256(2264 + 256), 2264 + 65536];
        for (uint256 i = 0; i < wrapLens.length; i++) {
            bytes memory big = new bytes(0x144 + wrapLens[i]);
            assembly {
                mcopy(add(big, 32), add(validLocal, 32), 2588)
                mstore(add(big, 0x144), mload(add(wrapLens, mul(i, 32))))
            }
            require(observeStatic(address(verifier), big).outcome == OUTCOME_FALSE, "wrapped sig len != false");
        }
    }

    function test_fundedNonZeroCallvalueReverts() public {
        VmLib.vm.deal(address(this), 10 ether);
        uint256[3] memory values = [uint256(1), 1 gwei, 1 ether];
        for (uint256 i = 0; i < values.length; i++) {
            CallObs memory obs = observeValueCall(address(verifier), validCd, values[i], DEFAULT_STIPEND);
            require(obs.outcome == OUTCOME_REVERT_EMPTY, "nonzero callvalue did not revert cleanly");
        }
    }

    function test_callRecorderClassificationSelfCheck() public {
        address emptyRev = deployRaw(hex"6003600a5f3960035ff35f5ffd");
        address nonemptyRev = deployRaw(hex"6004600a5f3960045ff360205ffd");
        address invalidOp = deployRaw(hex"6001600a5f3960015ff3fe");
        address oogLoop = deployRaw(hex"6003600a5f3960035ff35b5f56");
        // 200-iter decrement loop (~5,205 gas) then REVERT(0,0): exceeds 5,000 stipend but < 7,300 value budget.
        address slowRev = deployRaw(hex"600e600a5f39600e5ff36100c85b60019003806003575ffd");

        // Warm checks.
        CallObs memory obsEmpty = observeStatic(emptyRev, hex"", 100);
        require(obsEmpty.outcome == OUTCOME_REVERT_EMPTY && obsEmpty.childGas < 100, "100-gas empty revert");

        CallObs memory obsNonempty = observeStatic(nonemptyRev, hex"", 100);
        require(obsNonempty.outcome == OUTCOME_OTHER && obsNonempty.returndataSize == 32, "nonempty revert");

        require(observeStatic(invalidOp, hex"", 100).outcome == OUTCOME_HALT_OOG, "INVALID not HALT_OOG");
        require(observeStatic(oogLoop, hex"", 100).outcome == OUTCOME_HALT_OOG, "OOG loop not HALT_OOG");

        // Asymmetric EIP-2929 temperature checks: optimizer must NOT strip account warming.
        VmLib.vm.cool(emptyStop);
        CallObs memory coldCtrlInv = observeStatic(invalidOp, hex"", 100);
        require(coldCtrlInv.outcome == OUTCOME_HALT_OOG && coldCtrlInv.childGas == 100, "cold control broke INVALID");

        VmLib.vm.cool(emptyRev);
        CallObs memory coldTargetRev = observeStatic(emptyRev, hex"", 100);
        require(
            coldTargetRev.outcome == OUTCOME_REVERT_EMPTY && coldTargetRev.childGas < 100,
            "cold target misclassified empty revert"
        );

        // Value-call EIP-150 +2,300 gas stipend checks (stipend=5,000 => childBudget=7,300).
        VmLib.vm.deal(address(this), 1 ether);
        CallObs memory valSlowRev = observeValueCall(slowRev, hex"", 1, 5_000);
        require(
            valSlowRev.outcome == OUTCOME_REVERT_EMPTY && valSlowRev.childGas > 5_000 && valSlowRev.childGas < 7_300,
            "value-call 5,205-gas empty revert misclassified"
        );
        CallObs memory valInv = observeValueCall(invalidOp, hex"", 1, 5_000);
        require(valInv.outcome == OUTCOME_HALT_OOG && valInv.childGas == 7_300, "value-call INVALID != 7,300");
    }

    /// @notice Helper whose `STATICCALL(gas(), target, ...)` forwards `63/64` of its remaining parent
    ///         frame gas after a non-eliminable code-presence warm check, returning `gBefore` and `gAfter`.
    function eip150CallSiteProbe(address target, bytes calldata cd)
        external
        view
        returns (bool ok, uint256 gBefore, uint256 gAfter)
    {
        require(target.code.length > 0, "eip150CallSiteProbe: empty target");
        bytes memory mem = cd;
        uint256 rdSize;
        bytes32 word0;
        assembly {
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
        CallObs memory full = observeStatic(address(verifier), validCd);
        require(full.outcome == OUTCOME_TRUE, "valid anchor failed");
        uint256 childCost = full.childGas;
        require(childCost > 18_000 && childCost <= WORST_CASE_WARM_GAS - 100, "unexpected valid child gas");

        uint256[8] memory below = [uint256(0), 100, 500, 1_000, 5_000, 15_000, childCost - 10, childCost - 1];
        for (uint256 i = 0; i < below.length; i++) {
            require(observeStatic(address(verifier), validCd, below[i]).outcome != OUTCOME_TRUE, "underfunded true");
        }
        require(observeStatic(address(verifier), validCd, childCost).outcome == OUTCOME_TRUE, "exact childCost failed");

        // Parent-frame EIP-150 63/64 call-site gas bracket (-20 fail / +12 pass around theoretical site budget).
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
        uint256 approxSiteGas = callSiteBase + minRemaining;
        (bool okJustUnder, uint256 gUnder,) =
            this.eip150CallSiteProbe{gas: setupOverhead + approxSiteGas - 20}(address(verifier), validCd);
        require(!okJustUnder && gUnder < approxSiteGas, "underfunded EIP-150 parent frame succeeded");

        (bool okBracketHi, uint256 gHi,) =
            this.eip150CallSiteProbe{gas: setupOverhead + approxSiteGas + 12}(address(verifier), validCd);
        require(okBracketHi && gHi <= approxSiteGas + 12, "upper EIP-150 parent frame bracket failed");

        // Sampled low-gas sweeps (step 250 across 0..25,000 + step 5 around each rejection exit)
        // must never yield canonical true on invalid fixtures.
        for (uint256 g = 0; g <= 25_000; g += 250) {
            require(observeStatic(address(verifier), codewordRejCd, g).outcome != OUTCOME_TRUE, "codeword low gas");
            require(observeStatic(address(verifier), rootRejCd, g).outcome != OUTCOME_TRUE, "root low gas");
            require(observeStatic(address(verifier), wrongLenCd, g).outcome != OUTCOME_TRUE, "wrong-len low gas");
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
