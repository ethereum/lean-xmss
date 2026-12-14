// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

/// @notice Minimal dependency-free subset of Foundry 1.9.0's cheatcode interface (`Vm`).
/// @dev Struct layouts (`Gas`, `DirEntry`) and mutabilities match Foundry v1.9.0
///      `crates/cheatcodes/spec/src/vm.rs` exactly.
interface Vm {
    struct Gas {
        uint64 gasLimit;
        uint64 gasTotalUsed;
        uint64 gasMemoryUsed;
        int64 gasRefunded;
        uint64 gasRemaining;
        int64 gasStateUsed;
    }

    struct DirEntry {
        string errorMessage;
        string path;
        uint64 depth;
        bool isDir;
        bool isSymlink;
    }

    // Filesystem
    function readFile(string calldata path) external view returns (string memory data);
    function readFileBinary(string calldata path) external view returns (bytes memory data);
    function readDir(string calldata path) external view returns (DirEntry[] memory entries);
    function isFile(string calldata path) external view returns (bool result);

    // String & byte parsing / formatting
    function parseBytes(string calldata stringifiedValue) external pure returns (bytes memory parsedValue);
    function parseUint(string calldata stringifiedValue) external pure returns (uint256 parsedValue);
    function split(string calldata input, string calldata delimiter) external pure returns (string[] memory outputs);
    function toString(uint256 value) external pure returns (string memory stringifiedValue);
    function toString(int256 value) external pure returns (string memory stringifiedValue);
    function toString(bytes32 value) external pure returns (string memory stringifiedValue);
    function toString(bytes calldata value) external pure returns (string memory stringifiedValue);
    function toString(address value) external pure returns (string memory stringifiedValue);
    function toString(bool value) external pure returns (string memory stringifiedValue);

    // JSON parsing
    function parseJson(string calldata json, string calldata key)
        external
        pure
        returns (bytes memory abiEncodedData);
    function parseJsonString(string calldata json, string calldata key) external pure returns (string memory);
    function parseJsonUint(string calldata json, string calldata key) external pure returns (uint256);
    function parseJsonInt(string calldata json, string calldata key) external pure returns (int256);
    function parseJsonUintArray(string calldata json, string calldata key) external pure returns (uint256[] memory);
    function parseJsonBytes(string calldata json, string calldata key) external pure returns (bytes memory);
    function parseJsonBytesArray(string calldata json, string calldata key) external pure returns (bytes[] memory);
    function parseJsonArrayLength(string calldata json, string calldata key) external pure returns (uint256);
    function keyExistsJson(string calldata json, string calldata key) external view returns (bool);

    // Environment & test control
    function envOr(string calldata name, string calldata defaultValue) external view returns (string memory value);
    function skip(bool skipTest) external;
    function skip(bool skipTest, string calldata reason) external;
    function assume(bool condition) external pure;

    // EVM state & assertions
    function expectRevert(bytes calldata revertData) external;
    function etch(address target, bytes calldata newRuntimeBytecode) external;
    function deal(address account, uint256 newBalance) external;
    function lastFrameGas() external view returns (Gas memory);
}
