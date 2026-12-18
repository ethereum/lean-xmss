// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

/// @notice Minimal Foundry cheatcode interface (keeps `evm/` free of external git submodules).
interface Vm {
    function readFile(string calldata path) external view returns (string memory);
    function readFileBinary(string calldata path) external view returns (bytes memory);
    function parseBytes(string calldata s) external pure returns (bytes memory);
    function etch(address target, bytes calldata newRuntimeBytecode) external;
    function deal(address account, uint256 newBalance) external;
    function cool(address account) external;
    function skip(bool skipTest) external;
    function envOr(string calldata name, string calldata defaultValue) external view returns (string memory);
    function envOr(string calldata name, uint256 defaultValue) external view returns (uint256);
    function toString(uint256 value) external pure returns (string memory);
    function toString(bytes32 value) external pure returns (string memory);
    function toString(address value) external pure returns (string memory);
    function assume(bool condition) external pure;
}

library VmLib {
    Vm internal constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
}
