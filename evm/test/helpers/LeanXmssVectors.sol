// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {Vm} from "./Vm.sol";

/// @notice Reader for v1 verification vectors (`../vectors/cases.json` and `data.yaml`).
/// @dev Enforces exact source array length (`parseJsonArrayLength`), non-null required fields,
///      valid key/fails values, and strict line-by-line `data.yaml` decoding. Lexical JSON checks
///      (duplicate object keys, number token spelling, unknown fields) are enforced by the strict
///      Rust (`tools/vectors`), Lean 4 (`formal/VerifyVectors.lean`), and Python
///      (`scripts/verify_vectors.py`) validators.
library LeanXmssVectors {
    Vm private constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    string internal constant VECTORS = "../vectors/";
    string internal constant CASES = "../vectors/cases.json";

    uint256 internal constant TOTAL = 760;
    uint256 internal constant VALID = 235;
    uint256 internal constant REJECTED = 525;
    uint256 internal constant SIZE_ERRORS = 23;

    /// Bitmask flags for `Case.fails`: size, codeword, root.
    uint8 internal constant SIZE = 1;
    uint8 internal constant CODEWORD = 2;
    uint8 internal constant ROOT = 4;

    struct VerifyCase {
        bytes publicKey;
        uint32 leafIndex;
        bytes message;
        bytes signature;
        bool output;
    }

    struct Case {
        string path;
        string suite;
        string family;
        uint32 leaf;
        bool output;
        uint8 fails;
    }

    /// @notice Loads all cases from `../vectors/cases.json` (schema v1), verifying source array
    ///         length, non-null required fields, valid key kinds, and non-null `fails` arrays.
    function cases() internal view returns (Case[] memory listed) {
        string memory list = vm.readFile(CASES);
        require(vm.parseJsonUint(list, ".version") == 1, "cases.json: version must be 1");

        uint256 n = vm.parseJsonArrayLength(list, ".cases");
        require(n > 0, "cases.json: empty cases");

        string[] memory paths = strings(list, ".cases[*].path");
        string[] memory suites = strings(list, ".cases[*].suite");
        string[] memory families = strings(list, ".cases[*].family");
        string[] memory keys = strings(list, ".cases[*].key");
        uint256[] memory leaves = abi.decode(vm.parseJson(list, ".cases[*].leaf"), (uint256[]));
        bool[] memory outputs = abi.decode(vm.parseJson(list, ".cases[*].output"), (bool[]));
        string[][] memory fails = abi.decode(vm.parseJson(list, ".cases[*].fails"), (string[][]));

        require(
            paths.length == n && suites.length == n && families.length == n && keys.length == n
                && leaves.length == n && outputs.length == n && fails.length == n,
            "cases.json: missing fields or mismatched column lengths"
        );
        // Guard against JSON `null` silently decoding to `0` or `false`.
        require(withLeaf(list).length == n, "cases.json: null or negative leaf");
        require(
            withOutput(list, "true").length + withOutput(list, "false").length == n,
            "cases.json: non-boolean output"
        );

        listed = new Case[](n);
        for (uint256 i; i < n; i++) {
            require(
                bytes(paths[i]).length > 0 && bytes(suites[i]).length > 0
                    && bytes(families[i]).length > 0,
                "cases.json: empty/null string field"
            );
            require(
                eq(keys[i], "pruned") || eq(keys[i], "range") || eq(keys[i], "built"),
                paths[i]
            );
            require(leaves[i] <= type(uint32).max, paths[i]);
            uint8 f = failsOf(fails[i]);
            require(outputs[i] == (f == 0), paths[i]);
            listed[i] = Case(paths[i], suites[i], families[i], uint32(leaves[i]), outputs[i], f);
        }
    }

    /// @notice Verifies every row's `.fails` entry is a real JSON array (rejecting `"fails": null`
    ///         or non-array types) and matches the decoded length.
    function assertFailsArraysNonNull(string memory list, Case[] memory listed) internal pure {
        uint256 n = vm.parseJsonArrayLength(list, ".cases");
        require(n == listed.length, "cases.json: array length mismatch");
        for (uint256 i; i < n; i++) {
            uint256 failLen =
                vm.parseJsonArrayLength(list, string.concat(".cases[", vm.toString(i), "].fails"));
            uint256 expectedLen;
            if ((listed[i].fails & SIZE) != 0) expectedLen++;
            if ((listed[i].fails & CODEWORD) != 0) expectedLen++;
            if ((listed[i].fails & ROOT) != 0) expectedLen++;
            require(failLen == expectedLen, listed[i].path);
        }
    }

    /// @notice Paths of all valid cases in manifest order.
    function validPaths() internal view returns (string[] memory paths) {
        string memory list = vm.readFile(CASES);
        require(vm.parseJsonUint(list, ".version") == 1, "cases.json: version must be 1");
        require(vm.parseJsonArrayLength(list, ".cases") == TOTAL, "cases.json: unexpected total");
        paths = withOutput(list, "true");
        require(paths.length == VALID, "unexpected number of valid cases");
    }

    function withOutput(string memory list, string memory output) internal pure returns (string[] memory) {
        return strings(list, string.concat(".cases[?(@.output == ", output, ")].path"));
    }

    function withLeaf(string memory list) internal pure returns (string[] memory) {
        return strings(list, ".cases[?(@.leaf >= 0)].path");
    }

    function casesOf(string memory suite) internal view returns (Case[] memory found) {
        Case[] memory all = cases();
        uint256 count;
        for (uint256 i; i < all.length; i++) {
            if (eq(all[i].suite, suite)) count++;
        }
        found = new Case[](count);
        count = 0;
        for (uint256 i; i < all.length; i++) {
            if (eq(all[i].suite, suite)) found[count++] = all[i];
        }
    }

    function nameOf(Case memory c) internal pure returns (string memory) {
        string[] memory parts = vm.split(c.path, "/");
        return parts[parts.length - 1];
    }

    function failsOf(string[] memory names) private pure returns (uint8 fails) {
        string[3] memory checks = ["size", "codeword", "root"];
        uint256 read;
        for (uint256 check; check < checks.length; check++) {
            if (read < names.length && eq(names[read], checks[check])) {
                fails |= uint8(1 << check);
                read++;
            }
        }
        require(read == names.length, "unexpected fail check");
        require(fails == 0 || fails == SIZE || (fails & SIZE) == 0, "size mixed with other checks");
    }

    function strings(string memory json, string memory key) private pure returns (string[] memory) {
        return abi.decode(vm.parseJson(json, key), (string[]));
    }

    /// @notice Strictly parses `../vectors/<path>/data.yaml` (exact 6 LF lines, trailing `\n`,
    ///         single-quoted lowercase even-length hex, canonical decimal `uint32` leaf_index,
    ///         Boolean output).
    function load(string memory path) internal view returns (VerifyCase memory c) {
        string memory rawStr = vm.readFile(string.concat(VECTORS, path, "/data.yaml"));
        bytes memory raw = bytes(rawStr);
        require(raw.length > 0 && raw[raw.length - 1] == 0x0a, "data.yaml: missing trailing LF");
        for (uint256 i; i < raw.length;) {
            require(raw[i] != 0x0d, "data.yaml: CR forbidden");
            unchecked {
                i++;
            }
        }
        bytes memory body = new bytes(raw.length - 1);
        for (uint256 i; i < body.length;) {
            body[i] = raw[i];
            unchecked {
                i++;
            }
        }
        string[] memory lines = vm.split(string(body), "\n");
        require(lines.length == 6, "data.yaml: expected 6 lines");
        require(eq(lines[0], "input:"), "data.yaml: line 1 must be 'input:'");

        c.publicKey = parseQuotedHex(lines[1], "  public_key: ");
        c.leafIndex = parseCanonicalU32(stripPrefix(lines[2], "  leaf_index: "));
        c.message = parseQuotedHex(lines[3], "  message: ");
        c.signature = parseQuotedHex(lines[4], "  signature: ");
        if (eq(lines[5], "output: true")) c.output = true;
        else if (eq(lines[5], "output: false")) c.output = false;
        else revert("data.yaml: expected boolean output");
    }

    function stripPrefix(string memory line, string memory prefix) private pure returns (string memory) {
        bytes memory a = bytes(line);
        bytes memory p = bytes(prefix);
        require(a.length >= p.length, "data.yaml: missing prefix");
        for (uint256 i; i < p.length;) {
            require(a[i] == p[i], "data.yaml: bad prefix");
            unchecked {
                i++;
            }
        }
        bytes memory rest = new bytes(a.length - p.length);
        for (uint256 i; i < rest.length;) {
            rest[i] = a[p.length + i];
            unchecked {
                i++;
            }
        }
        return string(rest);
    }

    function parseQuotedHex(string memory line, string memory prefix) private pure returns (bytes memory) {
        bytes memory val = bytes(stripPrefix(line, prefix));
        require(val.length >= 4 && val[0] == "'" && val[val.length - 1] == "'", "data.yaml: unquoted hex");
        require(val[1] == "0" && val[2] == "x", "data.yaml: missing 0x");
        uint256 hexLen = val.length - 4;
        require(hexLen % 2 == 0, "data.yaml: odd hex length");
        bytes memory inner = new bytes(hexLen + 2);
        inner[0] = "0";
        inner[1] = "x";
        for (uint256 i; i < hexLen;) {
            bytes1 ch = val[3 + i];
            bool ok = (ch >= "0" && ch <= "9") || (ch >= "a" && ch <= "f");
            require(ok, "data.yaml: non-lowercase hex");
            inner[2 + i] = ch;
            unchecked {
                i++;
            }
        }
        return vm.parseBytes(string(inner));
    }

    function parseCanonicalU32(string memory text) private pure returns (uint32) {
        bytes memory b = bytes(text);
        require(b.length > 0 && b.length <= 10, "data.yaml: bad leaf_index length");
        if (b.length > 1) require(b[0] != "0", "data.yaml: leading zero leaf_index");
        for (uint256 i; i < b.length;) {
            require(b[i] >= "0" && b[i] <= "9", "data.yaml: non-digit leaf_index");
            unchecked {
                i++;
            }
        }
        uint256 val = vm.parseUint(text);
        require(val <= type(uint32).max, "data.yaml: leaf_index exceeds uint32");
        require(eq(vm.toString(val), text), "data.yaml: non-canonical leaf_index");
        return uint32(val);
    }

    function eq(string memory a, string memory b) internal pure returns (bool) {
        return keccak256(bytes(a)) == keccak256(bytes(b));
    }
}
