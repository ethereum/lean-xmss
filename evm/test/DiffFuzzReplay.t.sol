// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {ILeanXmss} from "../src/ILeanXmss.sol";
import {ReplayRunner} from "./helpers/ReplayRunner.sol";
import {VmLib} from "./helpers/Vm.sol";

/// @notice Batch replay harness invoked by `scripts/diff_fuzz.py` via `LEANXMSS_DIFF_BATCH`.
///         Always checks `LEANXMSS_DIFF_BATCH`; when invoked by `diff_fuzz.py`, the host script
///         additionally verifies the logged `diff_fuzz_replayed` count matches the batch size.
contract DiffFuzzReplayTest is ReplayRunner {
    event log_named_uint(string key, uint256 val);

    ILeanXmss internal verifier;

    function setUp() public {
        initControls();
        verifier = deployVerifier();
    }

    function test_replayDiffFuzzBatch() public {
        string memory batchPath = VmLib.vm.envOr("LEANXMSS_DIFF_BATCH", string(""));
        if (bytes(batchPath).length == 0) {
            return;
        }
        ReplayRecord[] memory recs = loadReplayBatch(batchPath);

        for (uint256 i = 0; i < recs.length; i++) {
            ReplayRecord memory r = recs[i];
            CallObs memory obs = observeStatic(address(verifier), r.calldataBytes);
            require(
                obs.outcome == r.expectedOutcome,
                string.concat(
                    "diff_fuzz outcome mismatch case=",
                    r.id,
                    " got=",
                    VmLib.vm.toString(obs.outcome),
                    " want=",
                    VmLib.vm.toString(r.expectedOutcome)
                )
            );
            require(
                obs.warmGas <= WORST_CASE_WARM_GAS,
                string.concat(
                    "diff_fuzz gas bound exceeded case=",
                    r.id,
                    " got=",
                    VmLib.vm.toString(obs.warmGas),
                    " max=",
                    VmLib.vm.toString(WORST_CASE_WARM_GAS)
                )
            );
            if ((r.flags & FLAG_EARLY_EXIT) != 0) {
                require(
                    obs.warmGas < 2_000,
                    string.concat("diff_fuzz expected early exit case=", r.id, " got=", VmLib.vm.toString(obs.warmGas))
                );
            }
            if ((r.flags & FLAG_FULL_PATH) != 0) {
                require(
                    obs.warmGas > 15_000,
                    string.concat("diff_fuzz expected full path case=", r.id, " got=", VmLib.vm.toString(obs.warmGas))
                );
            }
        }
        emit log_named_uint("diff_fuzz_replayed", recs.length);
    }
}
