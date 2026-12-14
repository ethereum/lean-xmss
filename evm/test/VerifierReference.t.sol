// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {CodewordCheckConformance} from "./helpers/CodewordCheckConformance.sol";
import {LeanXmssBuilder} from "./helpers/LeanXmssBuilder.sol";
import {LeanXmssReference} from "./helpers/LeanXmssReference.sol";
import {LeanXmssVectors} from "./helpers/LeanXmssVectors.sol";
import {SolidityVerifierConformance} from "./helpers/VerifierConformance.sol";

/// @notice Full conformance suite for `LeanXmssReference` (plain loop-based Solidity reference
///         verifier): all 760 cases, diagnostic `CODEWORD`/`ROOT` flags on all 737 well-sized
///         cases, independent reconstruction of all 3 traces and 6 sampled preimages,
///         size/bit/swap checks, and differential fuzzing.
contract VerifierReferenceTest is SolidityVerifierConformance {
    function setUp() public override {
        super.setUp();
        verifier = address(loops);
    }

    function checkCase(LeanXmssVectors.Case memory listed, LeanXmssVectors.VerifyCase memory c)
        internal
        view
        override
    {
        super.checkCase(listed, c);
        if (
            c.publicKey.length != KEY_LENGTH || c.message.length != MESSAGE_LENGTH
                || c.signature.length != SIGNATURE_LENGTH
        ) {
            assertEq(listed.fails, LeanXmssVectors.SIZE, listed.path);
            return;
        }
        (bool codeword, bytes20 reached) = loops.root(c.publicKey, c.leafIndex, c.message, c.signature);
        assertEq(codeword, (listed.fails & LeanXmssVectors.CODEWORD) == 0, listed.path);
        assertEq(
            reached == LeanXmssBuilder.rootOf(c.publicKey),
            (listed.fails & LeanXmssVectors.ROOT) == 0,
            listed.path
        );
    }

    /// @notice `verify` enforces exact field lengths; `root` reads fixed slices without checking trailing length.
    function test_VerifyChecksTheSizeAndRootDoesNot() public {
        LeanXmssVectors.VerifyCase memory c =
            LeanXmssVectors.load("verify/known_answer/verify_valid");
        assertTrue(loops.verify(c.publicKey, c.leafIndex, c.message, c.signature));

        bytes memory longer = bytes.concat(c.signature, bytes1(0));
        assertFalse(loops.verify(c.publicKey, c.leafIndex, c.message, longer));
        (bool codeword, bytes20 reached) = loops.root(c.publicKey, c.leafIndex, c.message, longer);
        assertTrue(codeword && reached == LeanXmssBuilder.rootOf(c.publicKey));

        bytes memory shorter = bytes.concat(c.signature);
        setLength(shorter, SIGNATURE_LENGTH - 1);
        assertFalse(loops.verify(c.publicKey, c.leafIndex, c.message, shorter));
        vm.expectRevert(bytes(""));
        loops.root(c.publicKey, c.leafIndex, c.message, shorter);
    }

    // --- Traces (`vectors/trace/*.json`) -----------------------------------------------------

    struct TraceParts {
        bytes20 root;
        bytes20 parameter;
        bytes message;
        uint32 leaf;
        bytes20 randomizer;
        bytes values;
        bytes siblings;
    }

    /// @notice Independently verifies all 3 pinned trace files and reconstructs every intermediate
    ///         value and all 6 sampled hash preimages directly from the case inputs.
    function test_TracesHaveTheValuesOfAVerification() public view {
        string[3] memory names = ["leaf_00000000", "leaf_ffffffff", "verify_valid"];
        string[3] memory expectedCases = [
            "verify/valid/leaf_00000000",
            "verify/valid/leaf_ffffffff",
            "verify/known_answer/verify_valid"
        ];
        string memory dir = string.concat(LeanXmssVectors.VECTORS, "trace");
        assertEq(vm.readDir(dir).length, names.length, "unexpected trace file count");
        for (uint256 i; i < names.length; i++) {
            this.checkTrace(
                vm.readFile(string.concat(dir, "/", names[i], ".json")), expectedCases[i]
            );
        }
    }

    function checkTrace(string calldata trace, string calldata expectedCase) external view {
        string memory casePath = vm.parseJsonString(trace, ".case");
        assertEq(casePath, expectedCase, "trace case mismatch");
        LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(casePath);
        assertTrue(c.output, casePath);

        TraceParts memory parts = TraceParts({
            root: LeanXmssBuilder.rootOf(c.publicKey),
            parameter: LeanXmssBuilder.parameterOf(c.publicKey),
            message: c.message,
            leaf: c.leafIndex,
            randomizer: LeanXmssBuilder.randomizerOf(c.signature),
            values: slice(c.signature, LeanXmssBuilder.VALUES, LeanXmssBuilder.SIBLINGS),
            siblings: slice(c.signature, LeanXmssBuilder.SIBLINGS, SIGNATURE_LENGTH)
        });
        assertEq(vm.parseJsonUint(trace, ".leafIndex"), uint256(parts.leaf), "leafIndex");
        assertEq(traceBytes20(trace, ".parameter"), parts.parameter, "parameter");
        assertEq(traceBytes20(trace, ".root"), parts.root, "root");

        (bytes20 digest, uint256[80] memory ds) = checkDigits(trace, parts);
        bytes memory ends = checkChainEnds(trace, parts, ds);
        (bytes20 leafHash, bytes20[32] memory nodes) = checkPath(trace, parts);
        checkHashes(trace, parts, digest, ds, ends, leafHash, nodes);
    }

    function checkDigits(string calldata trace, TraceParts memory parts)
        internal
        view
        returns (bytes20 digest, uint256[80] memory ds)
    {
        digest = loops.messageDigest(
            parts.randomizer, parts.parameter, parts.root, parts.leaf, parts.message
        );
        assertEq(traceBytes20(trace, ".digest"), digest, "digest");
        ds = loops.digits(digest);
        uint256[] memory traced = vm.parseJsonUintArray(trace, ".digits");
        assertEq(traced.length, ds.length, "digits length");
        uint256 sum;
        for (uint256 i; i < ds.length; i++) {
            assertEq(traced[i], ds[i], "digit");
            sum += ds[i];
        }
        assertEq(vm.parseJsonUint(trace, ".digitSum"), sum, "digitSum");
        assertEq(sum, LeanXmssBuilder.TARGET_SUM, "TARGET_SUM");
    }

    function checkChainEnds(
        string calldata trace,
        TraceParts memory parts,
        uint256[80] memory ds
    ) internal view returns (bytes memory ends) {
        bytes[] memory traced = vm.parseJsonBytesArray(trace, ".chainEnds");
        assertEq(traced.length, ds.length, "chainEnds length");
        for (uint256 i; i < traced.length; i++) {
            assertEq(traced[i].length, N, "chainEnd len");
            ends = bytes.concat(ends, traced[i]);
        }
        assertEq(ends, loops.chainEnds(parts.parameter, parts.leaf, ds, parts.values), "chainEnds");
    }

    function checkPath(string calldata trace, TraceParts memory parts)
        internal
        view
        returns (bytes20 leafHash, bytes20[32] memory nodesOut)
    {
        bool codeword;
        (codeword, leafHash) = loops.otsLeaf(
            parts.parameter, parts.root, parts.leaf, parts.message, parts.randomizer, parts.values
        );
        assertTrue(codeword, "trace codeword");
        assertEq(traceBytes20(trace, ".leaf"), leafHash, "computed leaf");
        bytes[] memory tracedNodes = vm.parseJsonBytesArray(trace, ".nodes");
        assertEq(tracedNodes.length, 32, "nodes length");
        bytes20 node = leafHash;
        for (uint256 level; level < 32; level++) {
            bytes20 sibling = bytes20(slice(parts.siblings, N * level, N * level + N));
            node = loops.parent(parts.parameter, parts.leaf, level, node, sibling);
            assertEq(tracedNodes[level].length, N, "node len");
            assertEq(bytes20(tracedNodes[level]), node, "node value");
            nodesOut[level] = node;
        }
        assertEq(node, parts.root, "final root");
    }

    /// @notice Independently reconstructs all 6 sampled hash preimages and outputs from the case inputs.
    function checkHashes(
        string calldata trace,
        TraceParts memory parts,
        bytes20 digest,
        uint256[80] memory ds,
        bytes memory ends,
        bytes20 leafHash,
        bytes20[32] memory nodes
    ) internal view {
        string[6] memory kinds = ["digest", "chainStep", "leaf", "node", "node", "node"];
        uint8[6] memory levels = [0, 0, 0, 1, 17, 32];
        assertFalse(vm.keyExistsJson(trace, ".hashes[6]"), "extra hash sample");

        for (uint256 i; i < kinds.length; i++) {
            string memory hash = string.concat(".hashes[", vm.toString(i), "]");
            assertEq(vm.parseJsonString(trace, string.concat(hash, ".hash")), kinds[i], "hash kind");
            bytes memory recordedIn = vm.parseJsonBytes(trace, string.concat(hash, ".input"));
            bytes20 recordedOut = traceBytes20(trace, string.concat(hash, ".output"));

            bytes memory expectedIn;
            bytes20 expectedOut;
            if (i == 0) {
                expectedIn = bytes.concat(
                    parts.randomizer,
                    parts.parameter,
                    parts.root,
                    LeanXmssReference.FRAME,
                    parts.message,
                    bytes4(parts.leaf)
                );
                expectedOut = digest;
            } else if (i == 1) {
                uint256 chainIdx = vm.parseJsonUint(trace, string.concat(hash, ".chain"));
                uint256 fromPos = vm.parseJsonUint(trace, string.concat(hash, ".from"));
                assertGe(chainIdx, 1, "chainStep chain >= 1");
                assertLt(chainIdx, 80, "chainStep chain < 80");
                assertGe(fromPos, 1, "chainStep from >= 1");
                assertLt(fromPos, 3, "chainStep from < 3");
                assertGe(fromPos, ds[chainIdx], "chainStep from >= digit");

                bytes20 cur = bytes20(slice(parts.values, N * chainIdx, N * chainIdx + N));
                for (uint256 pos = ds[chainIdx]; pos < fromPos; pos++) {
                    cur = LeanXmssReference.th(
                        parts.parameter,
                        LeanXmssReference.adrs(
                            LeanXmssReference.ADRS_CHAIN, parts.leaf, uint32(chainIdx), uint32(pos)
                        ),
                        bytes.concat(cur)
                    );
                }
                expectedIn = bytes.concat(
                    parts.parameter,
                    LeanXmssReference.adrs(
                        LeanXmssReference.ADRS_CHAIN, parts.leaf, uint32(chainIdx), uint32(fromPos)
                    ),
                    cur
                );
                expectedOut = bytes20(keccak256(expectedIn));
                // Also verify continuing from `expectedOut` reaches `chainEnds[chainIdx]`.
                bytes20 walk = expectedOut;
                for (uint256 pos = fromPos + 1; pos < 3; pos++) {
                    walk = LeanXmssReference.th(
                        parts.parameter,
                        LeanXmssReference.adrs(
                            LeanXmssReference.ADRS_CHAIN, parts.leaf, uint32(chainIdx), uint32(pos)
                        ),
                        bytes.concat(walk)
                    );
                }
                assertEq(walk, bytes20(slice(ends, N * chainIdx, N * chainIdx + N)), "chainStep end");
            } else if (i == 2) {
                expectedIn = bytes.concat(
                    parts.parameter,
                    LeanXmssReference.adrs(LeanXmssReference.ADRS_WOTS_PK, parts.leaf, 0, 0),
                    ends
                );
                expectedOut = leafHash;
            } else {
                uint256 level = levels[i];
                uint32 idx = uint32(uint64(parts.leaf) >> level);
                assertEq(vm.parseJsonUint(trace, string.concat(hash, ".level")), level, "node level");
                assertEq(vm.parseJsonUint(trace, string.concat(hash, ".index")), uint256(idx), "node index");
                bytes20 below = level == 1 ? leafHash : nodes[level - 2];
                bytes20 sib = bytes20(slice(parts.siblings, N * (level - 1), N * level));
                bool swapped = ((parts.leaf >> (level - 1)) & 1) == 1;
                expectedIn = bytes.concat(
                    parts.parameter,
                    LeanXmssReference.adrs(LeanXmssReference.ADRS_TREE, 0, uint32(level), idx),
                    swapped ? bytes.concat(sib, below) : bytes.concat(below, sib)
                );
                expectedOut = nodes[level - 1];
            }

            assertEq(recordedIn, expectedIn, kinds[i]);
            assertEq(bytes20(keccak256(expectedIn)), expectedOut, kinds[i]);
            assertEq(recordedOut, expectedOut, kinds[i]);
        }
    }

    function traceBytes20(string calldata trace, string memory key) internal pure returns (bytes20) {
        bytes memory raw = vm.parseJsonBytes(trace, key);
        assertEq(raw.length, N, key);
        return bytes20(raw);
    }

    function slice(bytes memory data, uint256 from, uint256 to) internal pure returns (bytes memory out) {
        out = new bytes(to - from);
        for (uint256 i; i < out.length; i++) {
            out[i] = data[from + i];
        }
    }

    // --- Changed bits and swapped parts ------------------------------------------------------

    function table_RejectsChangedBitsAtTheEndsOfEachPart(uint256 validCase) public view {
        assertEq(checkChangedBits(validPaths[validCase], false), 236);
    }

    function table_RejectsEveryChangedBit(uint256 base) public {
        vm.skip(!deep(), "requires FOUNDRY_PROFILE=deep");
        assertEq(checkChangedBits(validPaths[base], true), BITS);
    }

    function table_RejectsSwappedPartsNextToEachOther(uint256 validCase) public view {
        assertEq(checkSwappedParts(validPaths[validCase], false), PARTS - 1);
    }

    function table_RejectsEverySwappedPart(uint256 base) public {
        vm.skip(!deep(), "requires FOUNDRY_PROFILE=deep");
        assertEq(checkSwappedParts(validPaths[base], true), PARTS * (PARTS - 1) / 2);
    }

    // --- Differential fuzzing ----------------------------------------------------------------

    /// forge-config: default.fuzz.runs = 8
    /// forge-config: deep.fuzz.runs = 500
    function testFuzz_NewSignatureFromAValidCase(uint256 which, bytes32 seed) public view {
        checkNewSignatureFromAValidCase(which, seed);
    }

    /// forge-config: default.fuzz.runs = 8
    /// forge-config: deep.fuzz.runs = 500
    function testFuzz_NewSignatureAtAnyLeaf(uint32 leaf, uint8 shape, bytes32 seed) public view {
        checkNewSignatureAtAnyLeaf(leaf, shape, seed);
    }

    /// forge-config: default.fuzz.runs = 8
    /// forge-config: deep.fuzz.runs = 500
    function testFuzz_RejectsADigestThatIsNotACodeword(
        uint32 leaf,
        uint8 shape,
        uint8 kind,
        bytes32 seed
    ) public view {
        checkDigestThatIsNotACodeword(leaf, shape, kind, seed);
    }

    /// forge-config: default.fuzz.runs = 64
    /// forge-config: deep.fuzz.runs = 2000
    function testFuzz_RejectsRandomBytes(uint32 leaf, uint8 kind, bytes32 seed) public view {
        checkRandomBytes(leaf, kind, seed);
    }
}

/// @notice Exhaustive codeword check conformance directly on `LeanXmssReference.isCodeword`.
contract ReferenceCodewordCheckTest is CodewordCheckConformance {
    function isCodeword(bytes20 digest) internal view override returns (bool) {
        return loops.isCodeword(digest);
    }
}
