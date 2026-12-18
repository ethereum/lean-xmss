// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {ILeanXmss} from "../src/ILeanXmss.sol";
import {LeanXmss} from "../src/LeanXmss.sol";
import {ReplayRunner} from "./helpers/ReplayRunner.sol";
import {VmLib} from "./helpers/Vm.sol";

/// @notice Replays the canonical `vectors/verify/corpus.bin` suite against `evm/bytecode/leanxmss.hex`
///         and `ILeanXmss.verify`, checking exact outcomes, path-depth gas bounds, and all 320
///         `(chain, digit)` arms plus cross-pass digit inequality.
contract LeanXmssVectorsTest is ReplayRunner {
    event log_named_uint(string key, uint256 val);

    bytes20 internal constant FRAME = hex"00126c65616e584d53533a3136302d7631000000";
    uint256 internal constant EXPECTED_TOTAL = 333;
    uint256 internal constant EXPECTED_TRUE = 109;

    ILeanXmss internal verifier;

    function setUp() public {
        initControls();
        verifier = deployVerifier();
        require(LeanXmss.isValidVerifier(address(verifier)), "deployed verifier codehash mismatch");
    }

    function _digestOfArgs(bytes memory pk, bytes memory message, bytes memory sig) internal pure returns (bytes32) {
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

    function test_replayCanonicalCorpus() public {
        ReplayRecord[] memory recs = loadReplayBatch("../vectors/verify/corpus.bin");
        require(recs.length == EXPECTED_TOTAL, "unexpected corpus record count");

        uint256 nTrue;
        uint256 maxValidGas;
        bool[4][80] memory chainArm;
        bool seenCrossPass34;

        for (uint256 i = 0; i < recs.length; i++) {
            ReplayRecord memory r = recs[i];
            require(
                r.expectedOutcome == OUTCOME_TRUE || r.expectedOutcome == OUTCOME_FALSE,
                "unexpected outcome in canonical corpus"
            );
            CallObs memory obs = checkReplayRecord(address(verifier), r);
            (bytes memory pk, bytes memory message, bytes memory sig) = decodeVerifyArgs(r.calldataBytes);
            bool want = r.expectedOutcome == OUTCOME_TRUE;
            require(verifier.verify(pk, message, sig) == want, string.concat("ILeanXmss.verify mismatch on ", r.id));

            if (want) {
                nTrue++;
                if (obs.warmGas > maxValidGas) maxValidGas = obs.warmGas;
                bytes32 d = _digestOfArgs(pk, message, sig);
                if ((uint8(d[0]) & 3) != ((uint8(d[1]) >> 6) & 3)) seenCrossPass34 = true;
                for (uint256 c = 0; c < 80; c++) {
                    chainArm[c][(uint8(d[c / 4]) >> (6 - 2 * (c % 4))) & 3] = true;
                }
            }
        }

        require(nTrue == EXPECTED_TRUE, "unexpected valid count");
        require(seenCrossPass34, "missing cross-pass digit inequality witness");
        // All 320 (chain, digit) pairs imply every 4x4 lane arm and non-3 digits on chain 79.
        for (uint256 c = 0; c < 80; c++) {
            for (uint256 dig = 0; dig < 4; dig++) {
                require(chainArm[c][dig], string.concat("uncovered chain arm ", VmLib.vm.toString(c * 4 + dig)));
            }
        }
        emit log_named_uint("corpus_replayed_total", recs.length);
        emit log_named_uint("corpus_replayed_valid", nTrue);
        emit log_named_uint("corpus_max_valid_warm_gas", maxValidGas);
    }
}
