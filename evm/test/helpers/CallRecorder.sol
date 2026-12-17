// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {ILeanXmss} from "../../src/ILeanXmss.sol";
import {LeanXmss} from "../../src/LeanXmss.sol";
import {VmLib} from "./Vm.sol";

/// @notice Shared EVM call-outcome recorder and calibrated warm-gas harness.
/// @dev Distinguishes canonical `true`, canonical `false`, empty `REVERT` with remaining child gas,
///      OOG/invalid-opcode halt (or exhaustion on the final gas unit), and malformed payloads.
///      Consumes a real `EXTCODESIZE` check on both target and control before timing so Solc cannot
///      dead-code-eliminate EIP-2929 account warming, and accounts for EIP-150's +2,300 value stipend.
abstract contract CallRecorder {
    uint8 internal constant OUTCOME_TRUE = 1;
    uint8 internal constant OUTCOME_FALSE = 2;
    uint8 internal constant OUTCOME_REVERT_EMPTY = 3;
    uint8 internal constant OUTCOME_HALT_OOG = 4;
    uint8 internal constant OUTCOME_OTHER = 5;

    uint256 internal constant DEFAULT_STIPEND = 100_000;
    uint256 internal constant WORST_CASE_WARM_GAS = 20_200;
    uint256 internal constant VALUE_CALL_STIPEND = 2_300;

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
        return LeanXmss.requireValidVerifier(deployRaw(initcode));
    }

    function _rawStaticcall(address target, bytes memory cd, uint256 stipend)
        internal
        view
        returns (bool success, uint256 rdSize, bytes32 word0, uint256 rawGas)
    {
        require(gasleft() > 2 * stipend + 10_000, "CallRecorder: insufficient parent gas for stipend");
        assembly {
            mstore(0, 0x2222222222222222222222222222222222222222222222222222222222222222)
            let g0 := gas()
            success := staticcall(stipend, target, add(cd, 32), mload(cd), 0, 32)
            rawGas := sub(g0, gas())
            rdSize := returndatasize()
            word0 := mload(0)
        }
    }

    function _rawCallWithValue(address target, bytes memory cd, uint256 stipend, uint256 value)
        internal
        returns (bool success, uint256 rdSize, bytes32 word0, uint256 rawGas)
    {
        require(gasleft() > 2 * stipend + 25_000, "CallRecorder: insufficient parent gas for value call");
        assembly {
            mstore(0, 0x2222222222222222222222222222222222222222222222222222222222222222)
            let g0 := gas()
            success := call(stipend, target, value, add(cd, 32), mload(cd), 0, 32)
            rawGas := sub(g0, gas())
            rdSize := returndatasize()
            word0 := mload(0)
        }
    }

    function _classify(bool success, uint256 rdSize, bytes32 word0, uint256 childGas, uint256 childBudget)
        internal
        pure
        returns (uint8)
    {
        if (success) {
            if (rdSize == 32 && word0 == bytes32(uint256(1))) return OUTCOME_TRUE;
            if (rdSize == 32 && word0 == bytes32(0)) return OUTCOME_FALSE;
            return OUTCOME_OTHER;
        }
        if (rdSize != 0) return OUTCOME_OTHER;
        // Both accounts are warmed before timing, so exact exhaustion (OOG/INVALID, or a REVERT
        // spending its final gas unit) consumes `childBudget`, while an early REVERT refunds gas.
        if (childBudget == 0 || childGas >= childBudget) return OUTCOME_HALT_OOG;
        return OUTCOME_REVERT_EMPTY;
    }

    /// @notice Observes a warm STATICCALL against `target` using calibrated STOP subtraction.
    function observeStatic(address target, bytes memory cd, uint256 stipend)
        internal
        view
        returns (CallObs memory obs)
    {
        // Real code-presence checks warm both accounts under EIP-2929 without executing target code
        // and cannot be dead-code-eliminated by the optimizer.
        require(target.code.length > 0 && emptyStop.code.length > 0, "CallRecorder: empty static target");
        uint256 rawTarget;
        uint256 rawEmpty;
        (obs.success, obs.returndataSize, obs.word0, rawTarget) = _rawStaticcall(target, cd, stipend);
        (,,, rawEmpty) = _rawStaticcall(emptyStop, cd, stipend);
        require(rawTarget >= rawEmpty, "CallRecorder: negative static child gas");
        obs.childGas = rawTarget - rawEmpty;
        obs.warmGas = obs.childGas + 100;
        // Parent headroom guard guarantees `stipend` fits well below the 63/64 cap.
        obs.outcome = _classify(obs.success, obs.returndataSize, obs.word0, obs.childGas, stipend);
    }

    function observeStatic(address target, bytes memory cd) internal view returns (CallObs memory) {
        return observeStatic(target, cd, DEFAULT_STIPEND);
    }

    /// @notice Observes a CALL with `value > 0` after checking a payable control succeeds.
    /// @dev Under EIP-150 a non-zero value call grants the child `stipend + 2,300` total gas;
    ///      subtracting the 0-gas payable control yields exact child gas consumption (`0..stipend+2300`).
    function observeValueCall(address target, bytes memory cd, uint256 value, uint256 stipend)
        internal
        returns (CallObs memory obs)
    {
        require(value > 0, "CallRecorder: value must be nonzero");
        require(stipend >= 5_000, "CallRecorder: value call stipend must be >= 5000");
        require(address(this).balance >= 2 * value, "CallRecorder: caller needs >= 2*value");
        require(target.code.length > 0 && payableStop.code.length > 0, "CallRecorder: empty value target");

        (bool ctrlOk,,, uint256 rawCtrl) = _rawCallWithValue(payableStop, cd, stipend, value);
        require(ctrlOk, "CallRecorder: payable control unexpectedly failed");

        uint256 rawTarget;
        (obs.success, obs.returndataSize, obs.word0, rawTarget) = _rawCallWithValue(target, cd, stipend, value);
        require(rawTarget >= rawCtrl, "CallRecorder: negative value child gas");
        obs.childGas = rawTarget - rawCtrl;
        obs.warmGas = obs.childGas + 100;
        obs.outcome = _classify(obs.success, obs.returndataSize, obs.word0, obs.childGas, stipend + VALUE_CALL_STIPEND);
    }
}
