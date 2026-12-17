// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {ReplayRunner} from "./helpers/ReplayRunner.sol";
import {VmLib} from "./helpers/Vm.sol";

/// @notice Replays semantic bytecode mutation controls emitted by `evm/scripts/semantic_mutants.py`.
/// @dev Evaluates `__baseline__` first across all cases, then tests each mutant's explicit witness
///      case first before scanning the remaining corpus as a survivor fallback.
contract SemanticMutantsReplayTest is ReplayRunner {
    event log_string(string s);

    address internal constant TARGET = address(0x100000000000000000000000000000000000BEef);

    struct MutantEntry {
        string id;
        bytes32 witnessHash;
        bytes code;
    }

    function setUp() public {
        initControls();
        VmLib.vm.deal(address(this), 100 ether);
    }

    function _loadMutants(string memory path) internal view returns (MutantEntry[] memory entries) {
        bytes memory data = VmLib.vm.readFileBinary(path);
        require(data.length >= 12, "SemanticMutants: file too short");
        require(_readU32(data, 0) == 0x4c584d54, "SemanticMutants: bad LXMT magic");
        require(_readU32(data, 4) == 2, "SemanticMutants: unsupported LXMT version");
        uint32 count = _readU32(data, 8);
        require(count >= 2, "SemanticMutants: need baseline + >=1 mutant");

        entries = new MutantEntry[](count);
        uint256 pos = 12;
        for (uint256 i = 0; i < count; i++) {
            (entries[i].id,, pos) = _readId(data, pos);
            uint16 wLen = _readU16(data, pos);
            pos += 2;
            if (wLen > 0) {
                entries[i].witnessHash = keccak256(_slice(data, pos, wLen));
                pos += wLen;
            }
            (entries[i].code, pos) = _readBlob(data, pos);
            require(entries[i].code.length > 0, "SemanticMutants: empty mutant code");
        }
        require(pos == data.length, "SemanticMutants: trailing bytes past EOF");
    }

    function _runCase(ReplayRecord memory r) internal returns (CallObs memory) {
        if (r.callvalue > 0) {
            return observeValueCall(TARGET, r.calldataBytes, r.callvalue, DEFAULT_STIPEND);
        }
        return observeStatic(TARGET, r.calldataBytes, DEFAULT_STIPEND);
    }

    function _findWitnessIndex(ReplayRecord[] memory recs, bytes32 witnessHash) internal pure returns (uint256) {
        for (uint256 i = 0; i < recs.length; i++) {
            if (keccak256(bytes(recs[i].id)) == witnessHash) return i;
        }
        revert("SemanticMutants: missing witness case in batch");
    }

    function _checkOneCase(string memory mutId, ReplayRecord memory r, uint256 baseGas, bool gasDiff)
        internal
        returns (bool killed, bool newGasDiff, uint256 gasGot)
    {
        CallObs memory obs = _runCase(r);
        if (obs.outcome != r.expectedOutcome) {
            string memory kind = obs.outcome == OUTCOME_HALT_OOG ? "HALT_KILL" : "SEMANTIC_KILL";
            emit log_string(string.concat(
                    "mutant_result: ",
                    mutId,
                    " ",
                    kind,
                    " case=",
                    r.id,
                    " got=",
                    VmLib.vm.toString(obs.outcome),
                    " want=",
                    VmLib.vm.toString(r.expectedOutcome)
                ));
            return (true, gasDiff, 0);
        }
        if (!gasDiff && obs.warmGas != baseGas) {
            return (false, true, obs.warmGas);
        }
        return (false, gasDiff, 0);
    }

    function _evalOneMutant(MutantEntry memory mut, ReplayRecord[] memory recs, uint256[] memory baselineGas) internal {
        require(mut.witnessHash != bytes32(0), "SemanticMutants: mutant missing witness id");
        uint256 wIdx = _findWitnessIndex(recs, mut.witnessHash);
        VmLib.vm.etch(TARGET, mut.code);

        bool killed;
        bool gasDiff;
        string memory gasCase = "";
        uint256 gasGot;
        uint256 gasWant;

        // Evaluate the declared witness first so mutant obligations never depend on batch ordering.
        (killed, gasDiff, gasGot) = _checkOneCase(mut.id, recs[wIdx], baselineGas[wIdx], false);
        if (killed) return;
        if (gasDiff) {
            gasCase = recs[wIdx].id;
            gasWant = baselineGas[wIdx];
        }

        for (uint256 i = 0; i < recs.length; i++) {
            if (i == wIdx) continue;
            bool nextGasDiff;
            uint256 got;
            (killed, nextGasDiff, got) = _checkOneCase(mut.id, recs[i], baselineGas[i], gasDiff);
            if (killed) return;
            if (!gasDiff && nextGasDiff) {
                gasDiff = true;
                gasCase = recs[i].id;
                gasGot = got;
                gasWant = baselineGas[i];
            }
        }

        if (gasDiff) {
            emit log_string(string.concat(
                    "mutant_result: ",
                    mut.id,
                    " GAS_ONLY_DIFF case=",
                    gasCase,
                    " got=",
                    VmLib.vm.toString(gasGot),
                    " want=",
                    VmLib.vm.toString(gasWant)
                ));
        } else {
            emit log_string(string.concat("mutant_result: ", mut.id, " SURVIVED all_cases_matched"));
        }
    }

    function test_evaluateSemanticMutants() public {
        string memory mutPath = VmLib.vm.envOr("LEANXMSS_MUTANTS_BIN", string(""));
        string memory casesPath = VmLib.vm.envOr("LEANXMSS_MUTANT_CASES_BIN", string(""));
        if (bytes(mutPath).length == 0 || bytes(casesPath).length == 0) {
            VmLib.vm.skip(true);
            return;
        }

        MutantEntry[] memory mutants = _loadMutants(mutPath);
        ReplayRecord[] memory recs = loadReplayBatch(casesPath);
        require(
            keccak256(bytes(mutants[0].id)) == keccak256("__baseline__"),
            "SemanticMutants: entry 0 must be __baseline__"
        );

        VmLib.vm.etch(TARGET, mutants[0].code);
        uint256[] memory baselineGas = new uint256[](recs.length);
        for (uint256 i = 0; i < recs.length; i++) {
            CallObs memory obs = _runCase(recs[i]);
            require(
                obs.outcome == recs[i].expectedOutcome,
                string.concat(
                    "baseline mismatch on ",
                    recs[i].id,
                    " got=",
                    VmLib.vm.toString(obs.outcome),
                    " want=",
                    VmLib.vm.toString(recs[i].expectedOutcome)
                )
            );
            baselineGas[i] = obs.warmGas;
        }
        emit log_string(string.concat("mutant_result: __baseline__ BASELINE_OK cases=", VmLib.vm.toString(recs.length)));

        for (uint256 m = 1; m < mutants.length; m++) {
            _evalOneMutant(mutants[m], recs, baselineGas);
        }
    }
}
