// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {ILeanXmss} from "../src/ILeanXmss.sol";
import {LeanXmss} from "../src/LeanXmss.sol";
import {ReplayRunner} from "./helpers/ReplayRunner.sol";

/// @notice Check outcomes and gas through raw calls and typed verification.
contract LeanXmssVectorsTest is ReplayRunner {
    event log_named_uint(string key, uint256 val);

    uint256 internal constant EXPECTED_TOTAL = 333;
    uint256 internal constant EXPECTED_TRUE = 109;

    ILeanXmss internal verifier;

    function setUp() public {
        initControls();
        verifier = deployVerifier();
        require(LeanXmss.isValidVerifier(address(verifier)), "deployed verifier codehash mismatch");
    }

    function test_replayCanonicalCorpus() public {
        ReplayRecord[] memory recs = loadReplayBatch("../vectors/verify/corpus.bin");
        require(recs.length == EXPECTED_TOTAL, "unexpected corpus record count");

        uint256 nTrue;
        uint256 maxValidGas;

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
            }
        }

        require(nTrue == EXPECTED_TRUE, "unexpected valid count");
        emit log_named_uint("corpus_replayed_total", recs.length);
        emit log_named_uint("corpus_replayed_valid", nTrue);
        emit log_named_uint("corpus_max_valid_warm_gas", maxValidGas);
    }
}
