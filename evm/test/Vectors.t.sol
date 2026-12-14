// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {TestBase} from "./helpers/TestBase.sol";
import {Vm} from "./helpers/Vm.sol";
import {LeanXmssBuilder} from "./helpers/LeanXmssBuilder.sol";
import {LeanXmssReferenceHarness} from "./helpers/LeanXmssReferenceHarness.sol";
import {LeanXmssVectors} from "./helpers/LeanXmssVectors.sol";

/// @notice Standalone Foundry verification of the committed `vectors/` inventory,
///         schema v1 invariants, directory bijection, 320-arm coverage, and Foundry 1.9.0
///         cheatcode ABI compatibility checks (zero `forge-std`).
contract VectorsTest is TestBase {
    uint256[] public fixtureSmoke = [0, 1];
    uint256 private refundSlot;

    function setUp() public {
        refundSlot = 1;
    }

    /// @notice Verifies exact 10-suite order and frozen counts (760 total).
    function test_TheSuitesHaveTheirNumbersOfCases() public view {
        string[10] memory suites = [
            "known_answer",
            "valid",
            "leaf_index",
            "codeword",
            "tampered",
            "transplant",
            "root",
            "length",
            "degenerate",
            "shared_key"
        ];
        uint8[10] memory counts = [12, 233, 97, 22, 147, 58, 160, 20, 2, 9];
        LeanXmssVectors.Case[] memory all = LeanXmssVectors.cases();
        uint256 next;
        for (uint256 s; s < suites.length; s++) {
            for (uint256 i; i < counts[s]; i++) {
                assertLt(next, all.length, suites[s]);
                assertEq(all[next].suite, suites[s], all[next].path);
                next++;
            }
        }
        assertEq(next, all.length);
        assertEq(next, LeanXmssVectors.TOTAL);
    }

    /// @notice Verifies Boolean outputs, non-null leaves, non-null `fails` arrays, and exact counts.
    function test_TheOutputsAndTheLeavesOfTheList() public view {
        string memory list = vm.readFile(LeanXmssVectors.CASES);
        LeanXmssVectors.Case[] memory all = LeanXmssVectors.cases();
        LeanXmssVectors.assertFailsArraysNonNull(list, all);

        string[] memory accepted = LeanXmssVectors.withOutput(list, "true");
        string[] memory rejected = LeanXmssVectors.withOutput(list, "false");
        string[] memory withLeaf = LeanXmssVectors.withLeaf(list);

        uint256 seenTrue;
        uint256 seenFalse;
        uint256 sizeErrors;
        for (uint256 i; i < all.length; i++) {
            LeanXmssVectors.Case memory c = all[i];
            assertEq(withLeaf[i], c.path, c.path);
            if (c.output) {
                assertEq(c.fails, 0, c.path);
                assertEq(accepted[seenTrue++], c.path, c.path);
            } else {
                assertGt(c.fails, 0, c.path);
                assertEq(rejected[seenFalse++], c.path, c.path);
                if (c.fails == LeanXmssVectors.SIZE) sizeErrors++;
            }
        }
        assertEq(seenTrue, accepted.length);
        assertEq(seenTrue, LeanXmssVectors.VALID);
        assertEq(seenFalse, rejected.length);
        assertEq(seenFalse, LeanXmssVectors.REJECTED);
        assertEq(sizeErrors, LeanXmssVectors.SIZE_ERRORS);
    }

    /// @notice Verifies 1-to-1 bijection between `cases.json` and `vectors/verify/<suite>/<case>/data.yaml`,
    ///         rejecting symlinks, extra files, or nested subdirectories inside any case folder.
    function test_TheDirectoriesAreTheCasesOfTheList() public view {
        LeanXmssVectors.Case[] memory all = LeanXmssVectors.cases();
        bytes32[] memory hashes = new bytes32[](all.length);
        for (uint256 i; i < all.length; i++) {
            string memory path = all[i].path;
            assertTrue(vm.isFile(string.concat(LeanXmssVectors.VECTORS, path, "/data.yaml")), path);
            hashes[i] = keccak256(bytes(path));
            for (uint256 j; j < i; j++) {
                assertTrue(hashes[i] != hashes[j], path);
            }
            string memory expectedPath =
                string.concat("verify/", all[i].suite, "/", LeanXmssVectors.nameOf(all[i]));
            assertEq(path, expectedPath, path);
        }

        Vm.DirEntry[] memory suites = vm.readDir(string.concat(LeanXmssVectors.VECTORS, "verify"));
        assertEq(suites.length, 10, "suite count");
        uint256 found;
        for (uint256 i; i < suites.length; i++) {
            assertTrue(suites[i].isDir && !suites[i].isSymlink, suites[i].path);
            found += countCaseDirs(suites[i].path);
        }
        assertEq(found, all.length, "directory bijection");
    }

    function countCaseDirs(string memory dir) internal view returns (uint256 count) {
        Vm.DirEntry[] memory entries = vm.readDir(dir);
        uint256 files;
        for (uint256 i; i < entries.length; i++) {
            assertFalse(entries[i].isSymlink, entries[i].path);
            if (entries[i].isDir) {
                // Each case directory must contain ONLY its regular `data.yaml` (no nested dirs/extras).
                Vm.DirEntry[] memory caseEntries = vm.readDir(entries[i].path);
                assertEq(caseEntries.length, 1, entries[i].path);
                assertFalse(caseEntries[0].isDir || caseEntries[0].isSymlink, caseEntries[0].path);
                assertTrue(vm.isFile(string.concat(entries[i].path, "/data.yaml")), entries[i].path);
                count++;
            } else {
                files++;
            }
        }
        assertEq(files, 1, dir);
        assertTrue(vm.isFile(string.concat(dir, "/format.md")), dir);
    }

    /// @notice Exactly 235 cases verify: all 233 in `valid` + `known_answer/verify_valid` + `shared_key/leaf_00000265`.
    function test_OnlyTheValidCasesVerify() public view {
        LeanXmssVectors.Case[] memory all = LeanXmssVectors.cases();
        uint256 verified;
        for (uint256 i; i < all.length; i++) {
            LeanXmssVectors.Case memory c = all[i];
            if (c.output) verified++;
            bool expected = LeanXmssVectors.eq(c.suite, "valid")
                || LeanXmssVectors.eq(c.path, "verify/known_answer/verify_valid")
                || LeanXmssVectors.eq(c.path, "verify/shared_key/leaf_00000265");
            assertEq(c.output, expected, c.path);
            assertEq(c.fails == 0, expected, c.path);
        }
        assertEq(verified, LeanXmssVectors.VALID);
    }

    /// @notice The first 6 families of `valid` (before `arms_leaf0`) span 170 distinct leaf indices.
    function test_TheLeavesOfTheValidFamiliesDiffer() public view {
        LeanXmssVectors.Case[] memory valid = LeanXmssVectors.casesOf("valid");
        uint256 count;
        for (; !LeanXmssVectors.eq(valid[count].family, "arms_leaf0"); count++) {
            for (uint256 j; j < count; j++) {
                assertTrue(valid[count].leaf != valid[j].leaf, valid[count].path);
            }
        }
        assertEq(count, 170);
    }

    /// @notice Valid cases cover all 320 `(chain, digit)` arms at `leaf == 0` AND across `leaf != 0`.
    function test_ValidCasesTakeEveryArm() public {
        LeanXmssReferenceHarness loops = new LeanXmssReferenceHarness();
        LeanXmssVectors.Case[] memory all = LeanXmssVectors.cases();
        bool[4][80][2] memory taken;
        uint256[2] memory counts;
        for (uint256 i; i < all.length; i++) {
            if (!all[i].output) continue;
            (uint256 place, uint256[80] memory ds) = this.digitsOfCase(loops, all[i].path, all[i].leaf);
            counts[place]++;
            for (uint256 chain; chain < 80; chain++) {
                taken[place][chain][ds[chain]] = true;
            }
        }
        for (uint256 place; place < 2; place++) {
            for (uint256 arm; arm < 320; arm++) {
                assertTrue(taken[place][arm / 4][arm % 4], vm.toString(320 * place + arm));
            }
        }
        assertEq(counts[0] + counts[1], LeanXmssVectors.VALID);
        assertGt(counts[0], 0);
        assertGt(counts[1], 0);
    }

    function digitsOfCase(LeanXmssReferenceHarness loops, string calldata path, uint32 expectedLeaf)
        external
        view
        returns (uint256 place, uint256[80] memory ds)
    {
        LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(path);
        assertEq(c.leafIndex, expectedLeaf, path);
        bytes20 digest = loops.messageDigest(
            LeanXmssBuilder.randomizerOf(c.signature),
            LeanXmssBuilder.parameterOf(c.publicKey),
            LeanXmssBuilder.rootOf(c.publicKey),
            c.leafIndex,
            c.message
        );
        return (c.leafIndex == 0 ? 0 : 1, loops.digits(digest));
    }

    function writeRefundSlot(uint256 v) external {
        refundSlot = v;
    }

    /// @notice Foundry 1.9.0 smoke & ABI check: `./gas.json` read, 6-field `Vm.Gas` layout
    ///         (192-byte raw return + signed negative `gasRefunded`), and `log_string` decoded logs.
    function test_FoundrySmoke_FileReadsLastFrameGasAndLogs() public {
        string memory gasJson = vm.readFile("./gas.json");
        assertEq(vm.parseJsonUint(gasJson, ".embedded.execution_gas"), 22716, "embedded bound");
        assertEq(vm.parseJsonUint(gasJson, ".standalone.execution_gas"), 22931, "standalone bound");

        // Clear a warm non-zero storage slot then write 2 in a callee frame to trigger a negative refund.
        refundSlot = 0;
        this.writeRefundSlot(2);
        (bool okRaw, bytes memory rawGas) =
            address(vm).staticcall(abi.encodeWithSelector(Vm.lastFrameGas.selector));
        assertTrue(okRaw, "raw lastFrameGas");
        assertEq(rawGas.length, 192, "Vm.Gas ABI must be 6 words (192 bytes)");
        Vm.Gas memory g = vm.lastFrameGas();
        assertGt(g.gasTotalUsed, 0, "lastFrameGas used");
        assertGt(g.gasRemaining, 0, "lastFrameGas remaining");
        assertTrue(g.gasRefunded < 0, "expected negative gasRefunded");
        emit log_string("smoke:ok");
    }

    function table_FoundrySmoke_TableFixture(uint256 smoke) public pure {
        assertLt(smoke, 2);
    }
}
