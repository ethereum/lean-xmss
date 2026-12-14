// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {Vm} from "./Vm.sol";

/// @notice Minimal dependency-free Foundry test base (zero `forge-std`).
/// @dev Uses `event log_string(string)` (matching Foundry `--json -vv` `decoded_logs`) and
///      fail-fast reverting assertions so no failure is silently swallowed.
abstract contract TestBase {
    Vm internal constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    event log_string(string);
    event log_named_uint(string key, uint256 val);
    event log_named_string(string key, string val);

    function assertTrue(bool cond) internal pure {
        if (!cond) revert("assertTrue failed");
    }

    function assertTrue(bool cond, string memory err) internal pure {
        if (!cond) revert(string.concat("assertTrue failed: ", err));
    }

    function assertFalse(bool cond) internal pure {
        if (cond) revert("assertFalse failed");
    }

    function assertFalse(bool cond, string memory err) internal pure {
        if (cond) revert(string.concat("assertFalse failed: ", err));
    }

    function assertEq(bool a, bool b) internal pure {
        if (a != b) revert(string.concat("assertEq(bool): ", vm.toString(a), " != ", vm.toString(b)));
    }

    function assertEq(bool a, bool b, string memory err) internal pure {
        if (a != b) {
            revert(string.concat("assertEq(bool) ", err, ": ", vm.toString(a), " != ", vm.toString(b)));
        }
    }

    function assertEq(uint256 a, uint256 b) internal pure {
        if (a != b) revert(string.concat("assertEq(uint256): ", vm.toString(a), " != ", vm.toString(b)));
    }

    function assertEq(uint256 a, uint256 b, string memory err) internal pure {
        if (a != b) {
            revert(string.concat("assertEq(uint256) ", err, ": ", vm.toString(a), " != ", vm.toString(b)));
        }
    }

    function assertEq(int256 a, int256 b) internal pure {
        if (a != b) revert(string.concat("assertEq(int256): ", vm.toString(a), " != ", vm.toString(b)));
    }

    function assertEq(int256 a, int256 b, string memory err) internal pure {
        if (a != b) {
            revert(string.concat("assertEq(int256) ", err, ": ", vm.toString(a), " != ", vm.toString(b)));
        }
    }

    function assertEq(address a, address b) internal pure {
        if (a != b) revert(string.concat("assertEq(address): ", vm.toString(a), " != ", vm.toString(b)));
    }

    function assertEq(address a, address b, string memory err) internal pure {
        if (a != b) {
            revert(string.concat("assertEq(address) ", err, ": ", vm.toString(a), " != ", vm.toString(b)));
        }
    }

    function assertEq(bytes32 a, bytes32 b) internal pure {
        if (a != b) revert(string.concat("assertEq(bytes32): ", vm.toString(a), " != ", vm.toString(b)));
    }

    function assertEq(bytes32 a, bytes32 b, string memory err) internal pure {
        if (a != b) {
            revert(string.concat("assertEq(bytes32) ", err, ": ", vm.toString(a), " != ", vm.toString(b)));
        }
    }

    function assertEq(bytes memory a, bytes memory b) internal pure {
        bytes32 ha = keccak256(a);
        bytes32 hb = keccak256(b);
        if (a.length != b.length || ha != hb) {
            revert(bytesMismatch("assertEq(bytes)", a.length, b.length, ha, hb));
        }
    }

    function assertEq(bytes memory a, bytes memory b, string memory err) internal pure {
        bytes32 ha = keccak256(a);
        bytes32 hb = keccak256(b);
        if (a.length != b.length || ha != hb) {
            revert(bytesMismatch(string.concat("assertEq(bytes) ", err), a.length, b.length, ha, hb));
        }
    }

    function bytesMismatch(string memory label, uint256 la, uint256 lb, bytes32 ha, bytes32 hb)
        private
        pure
        returns (string memory)
    {
        string memory lens = string.concat(": len ", vm.toString(la), " vs ", vm.toString(lb));
        string memory hashes = string.concat(" (", vm.toString(ha), " != ", vm.toString(hb), ")");
        return string.concat(label, lens, hashes);
    }

    function assertEq(string memory a, string memory b) internal pure {
        if (keccak256(bytes(a)) != keccak256(bytes(b))) {
            revert(string.concat("assertEq(string): ", a, " != ", b));
        }
    }

    function assertEq(string memory a, string memory b, string memory err) internal pure {
        if (keccak256(bytes(a)) != keccak256(bytes(b))) {
            revert(string.concat("assertEq(string) ", err, ": ", a, " != ", b));
        }
    }

    function assertGt(uint256 a, uint256 b) internal pure {
        if (!(a > b)) revert(string.concat("assertGt: ", vm.toString(a), " <= ", vm.toString(b)));
    }

    function assertGt(uint256 a, uint256 b, string memory err) internal pure {
        if (!(a > b)) revert(string.concat("assertGt ", err, ": ", vm.toString(a), " <= ", vm.toString(b)));
    }

    function assertGt(int256 a, int256 b, string memory err) internal pure {
        if (!(a > b)) revert(string.concat("assertGt ", err, ": ", vm.toString(a), " <= ", vm.toString(b)));
    }

    function assertGe(uint256 a, uint256 b) internal pure {
        if (!(a >= b)) revert(string.concat("assertGe: ", vm.toString(a), " < ", vm.toString(b)));
    }

    function assertGe(uint256 a, uint256 b, string memory err) internal pure {
        if (!(a >= b)) revert(string.concat("assertGe ", err, ": ", vm.toString(a), " < ", vm.toString(b)));
    }

    function assertLt(uint256 a, uint256 b) internal pure {
        if (!(a < b)) revert(string.concat("assertLt: ", vm.toString(a), " >= ", vm.toString(b)));
    }

    function assertLt(uint256 a, uint256 b, string memory err) internal pure {
        if (!(a < b)) revert(string.concat("assertLt ", err, ": ", vm.toString(a), " >= ", vm.toString(b)));
    }

    function assertLe(uint256 a, uint256 b) internal pure {
        if (!(a <= b)) revert(string.concat("assertLe: ", vm.toString(a), " > ", vm.toString(b)));
    }

    function assertLe(uint256 a, uint256 b, string memory err) internal pure {
        if (!(a <= b)) revert(string.concat("assertLe ", err, ": ", vm.toString(a), " > ", vm.toString(b)));
    }
}
