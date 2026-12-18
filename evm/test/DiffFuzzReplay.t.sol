// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {ILeanXmss} from "../src/ILeanXmss.sol";
import {ReplayRunner} from "./helpers/ReplayRunner.sol";
import {VmLib} from "./helpers/Vm.sol";

/// @notice Batch replay harness invoked by `scripts/verifier_replay.py` via `LEANXMSS_DIFF_BATCH`.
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
            VmLib.vm.skip(true);
            return;
        }
        ReplayRecord[] memory recs = loadReplayBatch(batchPath);
        for (uint256 i = 0; i < recs.length; i++) {
            checkReplayRecord(address(verifier), recs[i]);
        }
        emit log_named_uint("diff_fuzz_replayed", recs.length);
    }
}
