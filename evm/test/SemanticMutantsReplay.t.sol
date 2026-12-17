// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {ReplayRunner} from "./helpers/ReplayRunner.sol";
import {VmLib} from "./helpers/Vm.sol";

/// @notice Replays semantic bytecode mutation controls emitted by `evm/scripts/semantic_mutants.py`.
/// @dev Evaluates record 0 (`__baseline__`, the unmodified canonical runtime) first across all cases,
///      then `vm.etch`es each mutant directly at `TARGET` with strict per-call gas and returndata bounds,
///      reporting semantic kills, halt/OOG kills, gas-only diffs (not counted as kills), and survivors.
contract SemanticMutantsReplayTest is ReplayRunner {
    event log_string(string s);

    address internal constant TARGET = address(0x100000000000000000000000000000000000BEef);

    struct MutantEntry {
        string id;
        bytes code;
    }

    function setUp() public {
        initControls();
        VmLib.vm.deal(address(this), 100 ether);
    }

    function _loadMutants(string memory path) internal view returns (MutantEntry[] memory entries) {
        bytes memory data = VmLib.vm.readFileBinary(path);
        require(data.length >= 10, "SemanticMutants: file too short");
        require(_readU32(data, 0) == 0x4c584d54, "SemanticMutants: bad LXMT magic");
        require(_readU16(data, 4) == 1, "SemanticMutants: bad LXMT version");
        uint32 count = _readU32(data, 6);
        require(count >= 2, "SemanticMutants: need baseline + >=1 mutant");

        entries = new MutantEntry[](count);
        uint256 pos = 10;
        for (uint256 i = 0; i < count; i++) {
            uint16 idLen = _readU16(data, pos);
            pos += 2;
            require(idLen > 0, "SemanticMutants: empty mutant id");
            bytes memory idB = _slice(data, pos, idLen);
            pos += idLen;
            uint32 codeLen = _readU32(data, pos);
            pos += 4;
            require(codeLen > 0, "SemanticMutants: empty mutant code");
            bytes memory code = _slice(data, pos, codeLen);
            pos += codeLen;
            entries[i] = MutantEntry({id: string(idB), code: code});
        }
        require(pos == data.length, "SemanticMutants: trailing bytes past EOF");
    }

    function _runCase(ReplayRecord memory r) internal returns (CallObs memory) {
        if ((r.flags & FLAG_USE_CALL_VALUE) != 0) {
            return observeValueCall(TARGET, r.calldataBytes, r.callvalue, DEFAULT_STIPEND);
        }
        return observeStatic(TARGET, r.calldataBytes, DEFAULT_STIPEND);
    }

    function _evalOneMutant(MutantEntry memory mut, ReplayRecord[] memory recs, uint256[] memory baselineGas) internal {
        VmLib.vm.etch(TARGET, mut.code);
        observeStatic(TARGET, recs[0].calldataBytes, DEFAULT_STIPEND);

        bool gasDiff = false;
        string memory gasCase = "";
        uint256 gasGot = 0;
        uint256 gasWant = 0;

        for (uint256 i = 0; i < recs.length; i++) {
            CallObs memory obs = _runCase(recs[i]);
            if (obs.outcome != recs[i].expectedOutcome) {
                string memory kind = obs.outcome == OUTCOME_HALT_OOG ? "HALT_KILL" : "SEMANTIC_KILL";
                emit log_string(string.concat(
                        "mutant_result: ",
                        mut.id,
                        " ",
                        kind,
                        " case=",
                        recs[i].id,
                        " got=",
                        VmLib.vm.toString(obs.outcome),
                        " want=",
                        VmLib.vm.toString(recs[i].expectedOutcome)
                    ));
                return;
            }
            if (!gasDiff && obs.warmGas != baselineGas[i]) {
                gasDiff = true;
                gasCase = recs[i].id;
                gasGot = obs.warmGas;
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
            return;
        }

        MutantEntry[] memory mutants = _loadMutants(mutPath);
        ReplayRecord[] memory recs = loadReplayBatch(casesPath);
        require(
            keccak256(bytes(mutants[0].id)) == keccak256("__baseline__"),
            "SemanticMutants: entry 0 must be __baseline__"
        );

        // 1. Mandatory baseline check on unmodified canonical runtime (warm controls first).
        VmLib.vm.etch(TARGET, mutants[0].code);
        observeStatic(TARGET, recs[0].calldataBytes, DEFAULT_STIPEND);
        observeValueCall(TARGET, recs[0].calldataBytes, 1, DEFAULT_STIPEND);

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

        // 2. Evaluate each semantic mutant against the exact same case suite.
        for (uint256 m = 1; m < mutants.length; m++) {
            _evalOneMutant(mutants[m], recs, baselineGas);
        }
    }
}
