// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {ILeanXmss} from "../src/ILeanXmss.sol";
import {LeanXmss} from "../src/LeanXmss.sol";
import {ReplayRunner} from "./helpers/ReplayRunner.sol";
import {VmLib} from "./helpers/Vm.sol";

/// @notice Replays the canonical `vectors/verify/corpus.bin` suite against `evm/bytecode/leanxmss.hex`
///         and the `ILeanXmss` interface, enforcing exact per-suite counts, warm gas bounds,
///         path-depth gas checks on isolated negatives, and 320 (chain, digit) + 4x4 lane arm coverage.
contract LeanXmssVectorsTest is ReplayRunner {
    event log_named_uint(string key, uint256 val);

    bytes20 internal constant FRAME = hex"00126c65616e584d53533a3136302d7631000000";

    uint256 internal constant EXPECTED_TOTAL = 333;
    uint256 internal constant EXPECTED_TRUE = 109;
    uint256 internal constant EXPECTED_FALSE = 224;

    ILeanXmss internal verifier;

    function setUp() public {
        initControls();
        verifier = deployVerifier();
        require(LeanXmss.isValidVerifier(address(verifier)), "deployed verifier codehash mismatch");
    }

    function _decodeArgs(bytes memory cd)
        internal
        pure
        returns (bytes memory pk, bytes memory message, bytes memory sig)
    {
        require(cd.length >= 0x64, "calldata too short for bytes ABI decode");
        bytes memory body = new bytes(cd.length - 4);
        assembly {
            mcopy(add(body, 32), add(cd, 36), sub(mload(cd), 4))
        }
        (pk, message, sig) = abi.decode(body, (bytes, bytes, bytes));
    }

    function _digestOfValidCalldata(bytes memory cd) internal pure returns (bytes32) {
        (bytes memory pk, bytes memory message, bytes memory sig) = _decodeArgs(cd);
        require(pk.length == 40 && message.length == 40 && sig.length == 2264, "bad valid lengths");
        bytes20 P;
        bytes20 root;
        bytes4 eBytes;
        bytes20 R;
        assembly {
            P := mload(add(pk, 32))
            root := mload(add(pk, 52))
            eBytes := mload(add(sig, 32))
            R := mload(add(sig, 36))
        }
        return keccak256(abi.encodePacked(R, P, root, FRAME, message, eBytes));
    }

    function _suiteIndex(string memory id) internal pure returns (uint256) {
        bytes memory b = bytes(id);
        uint256 slash = 0;
        while (slash < b.length && b[slash] != "/") {
            slash++;
        }
        bytes memory prefix = new bytes(slash);
        for (uint256 k = 0; k < slash; k++) {
            prefix[k] = b[k];
        }
        bytes32 h = keccak256(prefix);
        if (h == keccak256("lean_spec")) return 0;
        if (h == keccak256("valid")) return 1;
        if (h == keccak256("codeword")) return 2;
        if (h == keccak256("root")) return 3;
        if (h == keccak256("leaf_index")) return 4;
        if (h == keccak256("tampered")) return 5;
        if (h == keccak256("transplant")) return 6;
        if (h == keccak256("length")) return 7;
        if (h == keccak256("degenerate")) return 8;
        revert(string.concat("unknown suite prefix in ", id));
    }

    function test_replayCanonicalCorpus() public {
        ReplayRecord[] memory recs = loadReplayBatch("../vectors/verify/corpus.bin");
        require(recs.length == EXPECTED_TOTAL, "unexpected corpus record count");

        uint256 nTrue;
        uint256 nFalse;
        uint256 maxValidGas;
        uint256[9] memory suiteCounts;
        bool[4][80] memory chainArm;
        bool[4][4] memory laneArm;
        bool seenCrossPass34;
        bool seenLastChain79;

        for (uint256 i = 0; i < recs.length; i++) {
            ReplayRecord memory r = recs[i];
            suiteCounts[_suiteIndex(r.id)]++;
            CallObs memory obs = observeStatic(address(verifier), r.calldataBytes);
            require(
                obs.outcome == r.expectedOutcome,
                string.concat("outcome mismatch on ", r.id, " got=", VmLib.vm.toString(obs.outcome))
            );
            require(obs.warmGas <= WORST_CASE_WARM_GAS, string.concat("exceeded worst-case warm gas on ", r.id));

            if (r.expectedOutcome == OUTCOME_TRUE) {
                nTrue++;
                if (obs.warmGas > maxValidGas) maxValidGas = obs.warmGas;

                // Track 320 (chain, digit) and 4x4 lane arm coverage.
                bytes32 d = _digestOfValidCalldata(r.calldataBytes);
                uint256 d3 = (uint8(d[0]) >> 0) & 3;
                uint256 d4 = (uint8(d[1]) >> 6) & 3;
                if (d3 != d4) seenCrossPass34 = true;
                if ((uint8(d[19]) & 3) != 3) seenLastChain79 = true;
                for (uint256 c = 0; c < 80; c++) {
                    uint256 dig = (uint8(d[c / 4]) >> (6 - 2 * (c % 4))) & 3;
                    chainArm[c][dig] = true;
                    laneArm[c % 4][dig] = true;
                }
            } else if (r.expectedOutcome == OUTCOME_FALSE) {
                nFalse++;
                if ((r.flags & FLAG_EARLY_EXIT) != 0) {
                    require(obs.warmGas < 2_000, string.concat("expected early codeword exit on ", r.id));
                }
                if ((r.flags & FLAG_FULL_PATH) != 0) {
                    require(
                        obs.warmGas > 15_000, string.concat("root-only reject exited before final root check on ", r.id)
                    );
                }
            } else {
                revert("unexpected expectedOutcome in canonical corpus");
            }

            // Cross-check typed Solidity interface `ILeanXmss.verify` on every record.
            if ((r.flags & FLAG_VALID_TYPED) != 0) {
                (bytes memory pk, bytes memory message, bytes memory sig) = _decodeArgs(r.calldataBytes);
                bool want = r.expectedOutcome == OUTCOME_TRUE;
                require(verifier.verify(pk, message, sig) == want, string.concat("ILeanXmss.verify mismatch on ", r.id));
            }
        }

        require(nTrue == EXPECTED_TRUE, "unexpected valid count");
        require(nFalse == EXPECTED_FALSE, "unexpected false count");
        uint256[9] memory wantSuiteCounts = [uint256(6), 106, 17, 75, 34, 46, 31, 16, 2];
        for (uint256 s = 0; s < 9; s++) {
            require(
                suiteCounts[s] == wantSuiteCounts[s],
                string.concat("unexpected per-suite count at index ", VmLib.vm.toString(s))
            );
        }
        require(seenCrossPass34 && seenLastChain79, "missing cross-pass or chain-79 witnesses");

        for (uint256 c = 0; c < 80; c++) {
            for (uint256 dig = 0; dig < 4; dig++) {
                require(chainArm[c][dig], string.concat("uncovered chain arm ", VmLib.vm.toString(c * 4 + dig)));
            }
        }
        for (uint256 lane = 0; lane < 4; lane++) {
            for (uint256 dig = 0; dig < 4; dig++) {
                require(laneArm[lane][dig], "uncovered emitted 4x4 lane arm");
            }
        }
        emit log_named_uint("corpus_replayed_total", recs.length);
        emit log_named_uint("corpus_replayed_valid", nTrue);
        emit log_named_uint("corpus_max_valid_warm_gas", maxValidGas);
    }
}
