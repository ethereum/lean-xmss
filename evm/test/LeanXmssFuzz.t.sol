// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {ILeanXmss} from "../src/ILeanXmss.sol";
import {ReplayRunner} from "./helpers/ReplayRunner.sol";
import {VmLib} from "./helpers/Vm.sol";

/// @notice Zero-grind Foundry fuzz tests (random inputs including full 40/40/2264-byte payloads,
///         malformed ABI/padding/offsets/lengths/callvalue, low-gas safety, random bit-flips &
///         chunk-swaps) plus exhaustive 18,752-bit flip / 6,328-pair chunk-swap structural sweeps.
contract LeanXmssFuzzTest is ReplayRunner {
    event log_named_uint(string key, uint256 val);

    ILeanXmss internal verifier;
    bytes[] internal validCalldatas;
    bytes internal validLeaf0;
    bytes internal validLeafMax;
    bytes internal validLeafMixed;
    bytes internal codewordRejCd;
    bytes internal rootRejCd;

    function setUp() public {
        initControls();
        verifier = deployVerifier();
        ReplayRecord[] memory recs = loadReplayBatch("../vectors/verify/corpus.bin");
        for (uint256 i = 0; i < recs.length; i++) {
            if (recs[i].expectedOutcome == OUTCOME_TRUE) {
                validCalldatas.push(recs[i].calldataBytes);
                bytes32 h = keccak256(bytes(recs[i].id));
                if (h == keccak256("valid/leaf_00000000")) validLeaf0 = recs[i].calldataBytes;
                else if (h == keccak256("valid/leaf_ffffffff")) validLeafMax = recs[i].calldataBytes;
                else if (h == keccak256("valid/leaf_01020304")) validLeafMixed = recs[i].calldataBytes;
            } else if (codewordRejCd.length == 0 && (recs[i].flags & FLAG_EARLY_EXIT) != 0) {
                codewordRejCd = recs[i].calldataBytes;
            } else if (rootRejCd.length == 0 && (recs[i].flags & FLAG_FULL_PATH) != 0) {
                rootRejCd = recs[i].calldataBytes;
            }
        }
        require(
            validCalldatas.length == 109 && validLeaf0.length == 2596 && validLeafMax.length == 2596
                && validLeafMixed.length == 2596 && codewordRejCd.length == 2596 && rootRejCd.length == 2596,
            "failed to initialize fuzz fixtures"
        );
    }

    function _expandBytes(bytes32 seed, uint256 len) internal pure returns (bytes memory out) {
        out = new bytes(len);
        for (uint256 off = 0; off < len; off += 32) {
            bytes32 blk = keccak256(abi.encode(seed, off));
            uint256 copyLen = len - off < 32 ? len - off : 32;
            assembly {
                let dst := add(add(out, 32), off)
                if eq(copyLen, 32) {
                    mstore(dst, blk)
                }
                if lt(copyLen, 32) {
                    for { let k := 0 } lt(k, copyLen) { k := add(k, 1) } {
                        mstore8(add(dst, k), byte(k, blk))
                    }
                }
            }
        }
    }

    function testFuzz_randomInputs(uint8 shape, bytes calldata pk, bytes calldata message, bytes calldata sig)
        public
        view
    {
        bytes memory effPk;
        bytes memory effMsg;
        bytes memory effSig;
        if ((shape & 1) == 0) {
            // Half of fuzz runs synthesize full canonical 40 / 40 / 2264-byte random inputs so
            // the digest, codeword, and verification path get fuzzed rather than only the length gate.
            bytes32 seed = keccak256(abi.encode(shape, pk, message, sig));
            effPk = _expandBytes(keccak256(abi.encode(seed, uint256(0))), 40);
            effMsg = _expandBytes(keccak256(abi.encode(seed, uint256(1))), 40);
            effSig = _expandBytes(keccak256(abi.encode(seed, uint256(2))), 2264);
        } else {
            effPk = pk;
            effMsg = message;
            effSig = sig;
        }
        bytes memory cd = abi.encodeCall(verifier.verify, (effPk, effMsg, effSig));
        CallObs memory obs = observeStatic(address(verifier), cd);
        require(obs.outcome == OUTCOME_FALSE, "random input accepted or reverted");
        require(obs.warmGas <= WORST_CASE_WARM_GAS, "random input exceeded gas bound");
    }

    function testFuzz_abiMalformed(
        uint8 kind,
        uint256 dirtyBits,
        uint256 badOffset,
        uint256 badLen,
        bytes calldata tail
    ) public {
        uint256 mode = kind % 6;
        bytes memory cd = bytes.concat(validLeafMixed);

        if (mode == 0) {
            // Single dirty ABI padding region: pk (0xac..0xc3), msg (0x10c..0x123), or sig (0xa1c..0xa23).
            uint256 field = (kind / 6) % 3;
            if (field == 0) {
                uint256 mask = dirtyBits & type(uint192).max;
                VmLib.vm.assume(mask != 0);
                assembly {
                    mstore(add(cd, add(32, 0xac)), or(mload(add(cd, add(32, 0xac))), shl(64, mask)))
                }
            } else if (field == 1) {
                uint256 mask = dirtyBits & type(uint192).max;
                VmLib.vm.assume(mask != 0);
                assembly {
                    mstore(add(cd, add(32, 0x10c)), or(mload(add(cd, add(32, 0x10c))), shl(64, mask)))
                }
            } else {
                uint256 mask = dirtyBits & type(uint64).max;
                VmLib.vm.assume(mask != 0);
                assembly {
                    mstore(add(cd, add(32, 0xa1c)), or(mload(add(cd, add(32, 0xa1c))), shl(192, mask)))
                }
            }
            require(observeStatic(address(verifier), cd).outcome == OUTCOME_REVERT_EMPTY, "dirty padding must revert");
        } else if (mode == 1) {
            // Simultaneous pk + msg dirty padding with identical 192-bit mask (kills OR -> XOR).
            uint256 mask = dirtyBits & type(uint192).max;
            VmLib.vm.assume(mask != 0);
            assembly {
                mstore(add(cd, add(32, 0xac)), or(mload(add(cd, add(32, 0xac))), shl(64, mask)))
                mstore(add(cd, add(32, 0x10c)), or(mload(add(cd, add(32, 0x10c))), shl(64, mask)))
            }
            require(observeStatic(address(verifier), cd).outcome == OUTCOME_REVERT_EMPTY, "paired dirty must revert");
        } else if (mode == 2) {
            // Out-of-bounds offset for one of the 3 args.
            uint256 whichArg = (kind / 6) % 3;
            VmLib.vm.assume(badOffset > 2596 - 0x24);
            uint256 slot = whichArg == 0 ? 0x24 : (whichArg == 1 ? 0x44 : 0x64);
            assembly {
                mstore(add(cd, slot), badOffset)
            }
            require(observeStatic(address(verifier), cd).outcome == OUTCOME_REVERT_EMPTY, "bad offset must revert");
        } else if (mode == 3) {
            // Declared length exceeding available calldata for sig.
            VmLib.vm.assume(badLen > 2596 - 0x144);
            assembly {
                mstore(add(cd, 0x144), badLen)
            }
            require(
                observeStatic(address(verifier), cd).outcome == OUTCOME_REVERT_EMPTY, "overflow/trunc len must revert"
            );
        } else if (mode == 4) {
            // Canonical 2596B + arbitrary trailing bytes (capped at 256B) preserves Boolean.
            uint256 extraLen = tail.length > 256 ? 256 : tail.length;
            bytes memory ext = new bytes(2596 + extraLen);
            bytes memory src = (kind & 0x80) == 0 ? validLeafMixed : rootRejCd;
            assembly {
                mcopy(add(ext, 32), add(src, 32), 2596)
            }
            for (uint256 i = 0; i < extraLen; i++) {
                ext[2596 + i] = tail[i];
            }
            uint8 want = (kind & 0x80) == 0 ? OUTCOME_TRUE : OUTCOME_FALSE;
            require(observeStatic(address(verifier), ext).outcome == want, "trailing bytes altered outcome");
        } else {
            // Funded nonzero callvalue must revert cleanly with child gas remaining.
            uint256 val = (dirtyBits % 1 ether) + 1;
            VmLib.vm.deal(address(this), 2 * val);
            require(
                observeValueCall(address(verifier), cd, val, DEFAULT_STIPEND).outcome == OUTCOME_REVERT_EMPTY,
                "nonzero callvalue must revert"
            );
        }
    }

    function testFuzz_lowGasInvalid(uint256 stipend, bool useRootReject) public view {
        uint256 g = stipend % 25_001;
        bytes memory cd = useRootReject ? rootRejCd : codewordRejCd;
        require(observeStatic(address(verifier), cd, g).outcome != OUTCOME_TRUE, "invalid accepted under low gas");
    }

    /// @dev Maps logical value bit index `0..18,751` to canonical `verify(bytes,bytes,bytes)` calldata:
    ///      0..319: pk (40B at 0x84..0xac), 320..639: message (40B at 0xe4..0x10c),
    ///      640..18751: sig (2264B at 0x144..0xa1c, starting with 4B leaf index e).
    function _valueBitLocation(uint256 logicalBit) internal pure returns (uint256 byteOff, uint8 mask) {
        uint256 b = logicalBit / 8;
        mask = uint8(1 << (logicalBit % 8));
        if (b < 40) byteOff = 0x84 + b;
        else if (b < 80) byteOff = 0xe4 + (b - 40);
        else byteOff = 0x144 + (b - 80);
    }

    /// @dev Swaps two 20-byte chunks after the 4-byte leaf index (chunks 0..112 at 0x148..0xa1c).
    function _swapSigChunks(bytes memory cd, uint256 a, uint256 b) internal pure returns (bool equal) {
        uint256 offA = 0x148 + a * 20;
        uint256 offB = 0x148 + b * 20;
        equal = true;
        for (uint256 k = 0; k < 20; k++) {
            bytes1 x = cd[offA + k];
            bytes1 y = cd[offB + k];
            if (x != y) equal = false;
            cd[offA + k] = y;
            cd[offB + k] = x;
        }
    }

    function testFuzz_perturbValid(uint256 which, uint256 logicalBit, uint256 chunkA, uint256 chunkB) public view {
        bytes memory cd = bytes.concat(validCalldatas[which % validCalldatas.length]);

        // 1. Single value-bit flip across all 18,752 value bits must return false.
        (uint256 byteOff, uint8 mask) = _valueBitLocation(logicalBit % 18_752);
        cd[byteOff] ^= bytes1(mask);
        require(observeStatic(address(verifier), cd).outcome == OUTCOME_FALSE, "perturbed value bit accepted");
        cd[byteOff] ^= bytes1(mask);

        // 2. Swap two distinct 20-byte signature chunks (0..112): accepted iff chunks are equal.
        uint256 a = chunkA % 113;
        uint256 b = chunkB % 113;
        if (a == b) b = (b + 1) % 113;
        bool equal = _swapSigChunks(cd, a, b);
        uint8 want = equal ? OUTCOME_TRUE : OUTCOME_FALSE;
        require(observeStatic(address(verifier), cd).outcome == want, "swapped sig chunks wrong outcome");
    }

    function _checkAllValueBitsAndChunkSwaps(bytes memory baseCd) internal view {
        bytes memory cd = bytes.concat(baseCd);
        for (uint256 bit = 0; bit < 18_752; bit++) {
            (uint256 byteOff, uint8 mask) = _valueBitLocation(bit);
            cd[byteOff] ^= bytes1(mask);
            require(observeStatic(address(verifier), cd).outcome == OUTCOME_FALSE, "exhaustive bit flip accepted");
            cd[byteOff] ^= bytes1(mask);
        }
        for (uint256 a = 0; a < 113; a++) {
            for (uint256 b = a + 1; b < 113; b++) {
                bool equal = _swapSigChunks(cd, a, b);
                uint8 want = equal ? OUTCOME_TRUE : OUTCOME_FALSE;
                require(observeStatic(address(verifier), cd).outcome == want, "exhaustive chunk swap wrong outcome");
                _swapSigChunks(cd, a, b);
            }
        }
        require(observeStatic(address(verifier), cd).outcome == OUTCOME_TRUE, "restored fixture failed");
    }

    /// @notice Exhaustive 18,752-bit flip + 6,328-pair chunk swap sweep.
    ///         Default profile tests 3 curated anchors (75,240 calls).
    ///         Nightly sets `LEANXMSS_SWEEP_COUNT` and `LEANXMSS_SWEEP_SEED` to rotate across the wider corpus.
    function test_exhaustiveBitFlipsAndChunkSwaps() public {
        uint256 sweepCount = VmLib.vm.envOr("LEANXMSS_SWEEP_COUNT", uint256(0));
        if (sweepCount == 0) {
            _checkAllValueBitsAndChunkSwaps(validLeaf0);
            _checkAllValueBitsAndChunkSwaps(validLeafMax);
            _checkAllValueBitsAndChunkSwaps(validLeafMixed);
            emit log_named_uint("exhaustive_sweep_cases", 3);
            return;
        }
        uint256 seed = VmLib.vm.envOr("LEANXMSS_SWEEP_SEED", uint256(1));
        uint256 total = validCalldatas.length;
        if (sweepCount > total) sweepCount = total;
        uint256 start = uint256(keccak256(abi.encode(seed))) % total;
        // Stride coprime to 109 (109 is prime) visits distinct cases cleanly.
        for (uint256 k = 0; k < sweepCount; k++) {
            uint256 idx = (start + k * 37) % total;
            _checkAllValueBitsAndChunkSwaps(validCalldatas[idx]);
        }
        emit log_named_uint("exhaustive_sweep_cases", sweepCount);
    }
}
