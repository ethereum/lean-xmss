// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {ILeanXmss} from "../../src/ILeanXmss.sol";
import {LeanXmss} from "../../src/LeanXmss.sol";
import {VmLib} from "./Vm.sol";

/// @notice Shared EVM call-outcome recorder and calibrated warm-gas harness.
/// @dev Distinguishes canonical `true`, canonical `false`, empty `REVERT` with remaining child gas,
///      OOG/invalid-opcode halt, and malformed return/revert payloads. Explicitly warms accounts via
///      `EXTCODEHASH` (no code execution) so cold/warm access differences cannot skew classification.
abstract contract CallRecorder {
    uint8 internal constant OUTCOME_TRUE = 1;
    uint8 internal constant OUTCOME_FALSE = 2;
    uint8 internal constant OUTCOME_REVERT_EMPTY = 3;
    uint8 internal constant OUTCOME_HALT_OOG = 4;
    uint8 internal constant OUTCOME_OTHER = 5;

    uint256 internal constant DEFAULT_STIPEND = 100_000;
    uint256 internal constant WORST_CASE_WARM_GAS = 20_200;

    struct CallObs {
        bool success;
        uint256 returndataSize;
        bytes32 word0;
        uint256 childGas;
        uint256 warmGas;
        uint8 outcome;
    }

    address internal emptyStop;
    address internal payableStop;

    function initControls() internal {
        emptyStop = deployRaw(hex"6001600a5f3960015ff300");
        // Identical 1-byte STOP runtime accepts value on CALL (used as payable control).
        payableStop = deployRaw(hex"6001600a5f3960015ff300");
    }

    function deployRaw(bytes memory initcode) internal returns (address deployed) {
        assembly {
            deployed := create(0, add(initcode, 32), mload(initcode))
        }
        require(deployed != address(0), "CallRecorder: deployRaw failed");
    }

    function deployVerifier() internal returns (ILeanXmss) {
        bytes memory initcode = VmLib.vm.parseBytes(VmLib.vm.readFile("bytecode/leanxmss_initcode.hex"));
        address addr = deployRaw(initcode);
        return LeanXmss.requireValidVerifier(addr);
    }

    function _rawStaticcall(address target, bytes memory cd, uint256 stipend)
        internal
        view
        returns (bool success, uint256 rdSize, bytes32 word0, uint256 rawGas, uint256 forwarded)
    {
        require(gasleft() > 2 * stipend + 10_000, "CallRecorder: insufficient parent gas for stipend");
        assembly {
            // Warm target in EIP-2929 accessed_addresses without executing target code.
            pop(extcodehash(target))
            // Poison scratch slot so untouched memory can never look like 0 or 1.
            mstore(0, 0x2222222222222222222222222222222222222222222222222222222222222222)
            let g0 := gas()
            success := staticcall(stipend, target, add(cd, 32), mload(cd), 0, 32)
            rawGas := sub(g0, gas())
            rdSize := returndatasize()
            word0 := mload(0)
            // With parent gas >> stipend, actual forwarded gas equals stipend (bounded by 63/64 rule).
            g0 := sub(g0, div(g0, 64))
            forwarded := stipend
            if lt(g0, forwarded) { forwarded := g0 }
        }
    }

    function _rawCallWithValue(address target, bytes memory cd, uint256 stipend, uint256 value)
        internal
        returns (bool success, uint256 rdSize, bytes32 word0, uint256 rawGas, uint256 forwarded)
    {
        require(gasleft() > 2 * stipend + 25_000, "CallRecorder: insufficient parent gas for value call");
        assembly {
            pop(extcodehash(target))
            mstore(0, 0x2222222222222222222222222222222222222222222222222222222222222222)
            let g0 := gas()
            success := call(stipend, target, value, add(cd, 32), mload(cd), 0, 32)
            rawGas := sub(g0, gas())
            rdSize := returndatasize()
            word0 := mload(0)
            g0 := sub(g0, div(g0, 64))
            forwarded := stipend
            if lt(g0, forwarded) { forwarded := g0 }
        }
    }

    function _classify(bool success, uint256 rdSize, bytes32 word0, uint256 childGas, uint256 forwarded)
        internal
        pure
        returns (uint8)
    {
        if (success) {
            if (rdSize == 32 && word0 == bytes32(uint256(1))) return OUTCOME_TRUE;
            if (rdSize == 32 && word0 == bytes32(0)) return OUTCOME_FALSE;
            return OUTCOME_OTHER;
        }
        // Check nonempty returndata FIRST: OOG/INVALID halts always produce empty returndata.
        if (rdSize != 0) return OUTCOME_OTHER;
        // With both accounts warmed via EXTCODEHASH, exact OOG/INVALID consumes all `forwarded` gas
        // (`childGas == forwarded`), whereas REVERT(0,0) refunds remaining gas (`childGas < forwarded`).
        if (forwarded == 0 || childGas >= forwarded) return OUTCOME_HALT_OOG;
        return OUTCOME_REVERT_EMPTY;
    }

    /// @notice Observes a warm STATICCALL against `target` using calibrated STOP subtraction.
    function observeStatic(address target, bytes memory cd, uint256 stipend)
        internal
        view
        returns (CallObs memory obs)
    {
        uint256 rawTarget;
        uint256 rawEmpty;
        uint256 forwarded;
        (obs.success, obs.returndataSize, obs.word0, rawTarget, forwarded) = _rawStaticcall(target, cd, stipend);
        (,,, rawEmpty,) = _rawStaticcall(emptyStop, cd, stipend);
        obs.childGas = rawTarget > rawEmpty ? rawTarget - rawEmpty : 0;
        obs.warmGas = obs.childGas + 100;
        obs.outcome = _classify(obs.success, obs.returndataSize, obs.word0, obs.childGas, forwarded);
    }

    function observeStatic(address target, bytes memory cd) internal view returns (CallObs memory) {
        return observeStatic(target, cd, DEFAULT_STIPEND);
    }

    /// @notice Observes a CALL with `value > 0` against `target` after checking a payable control succeeds.
    /// @dev Requires `stipend >= 5_000` so the EIP-150 2,300-gas value stipend cannot mask exhaustion:
    ///      a clean early revert consumes <= 2,300 gas (caller pays 0 of `stipend`), whereas OOG/INVALID
    ///      consumes all `stipend` gas (`childGas == forwarded`).
    function observeValueCall(address target, bytes memory cd, uint256 value, uint256 stipend)
        internal
        returns (CallObs memory obs)
    {
        require(value > 0, "CallRecorder: value must be nonzero");
        require(stipend >= 5_000, "CallRecorder: value call stipend must be >= 5000");
        require(address(this).balance >= 2 * value, "CallRecorder: caller needs >= 2*value");
        (bool ctrlOk,,, uint256 rawCtrl,) = _rawCallWithValue(payableStop, cd, stipend, value);
        require(ctrlOk, "CallRecorder: payable control unexpectedly failed");

        uint256 rawTarget;
        uint256 forwarded;
        (obs.success, obs.returndataSize, obs.word0, rawTarget, forwarded) =
            _rawCallWithValue(target, cd, stipend, value);
        obs.childGas = rawTarget > rawCtrl ? rawTarget - rawCtrl : 0;
        obs.warmGas = obs.childGas + 100;
        obs.outcome = _classify(obs.success, obs.returndataSize, obs.word0, obs.childGas, forwarded);
    }
}
