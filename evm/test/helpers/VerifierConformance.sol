// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {TestBase} from "./TestBase.sol";
import {Vm} from "./Vm.sol";
import {LeanXmssBuilder} from "./LeanXmssBuilder.sol";
import {LeanXmssReferenceHarness} from "./LeanXmssReferenceHarness.sol";
import {LeanXmssVectors} from "./LeanXmssVectors.sol";

/// @notice Shared conformance suite run across every leanXMSS verifier surface:
///         `LeanXmssReference`, `LeanXmssStandalone`, and the four `PC = 4` embedded hosts.
abstract contract VerifierConformance is TestBase {
    uint256 internal constant KEY_LENGTH = LeanXmssBuilder.KEY_LENGTH;
    uint256 internal constant MESSAGE_LENGTH = LeanXmssBuilder.MESSAGE_LENGTH;
    uint256 internal constant SIGNATURE_LENGTH = LeanXmssBuilder.SIGNATURE_LENGTH;
    uint256 internal constant N = LeanXmssBuilder.N;
    /// 113 20-byte parts of a signature: R (1) + chain values (80) + siblings (32).
    uint256 internal constant PARTS = 113;
    /// Total input bits across key (40 B), explicit leaf index (4 B), message (40 B), and signature (2,260 B).
    uint256 internal constant BITS = 8 * (KEY_LENGTH + 4 + MESSAGE_LENGTH + SIGNATURE_LENGTH);
    /// Sweep binary record layout: `key (40) || BE32(e) (4) || message (40) || signature (2,260)` = 2,344 bytes.
    uint256 internal constant SWEEP_INPUT = KEY_LENGTH + 4 + MESSAGE_LENGTH + SIGNATURE_LENGTH;
    /// Records per canonical sweep shard (`0.bin`, `1.bin`, ...).
    uint256 internal constant SWEEP_FILE_LEAVES = 256;

    LeanXmssReferenceHarness internal loops;
    string[] internal validPaths;
    bool internal isDeepProfile;

    uint256[] public fixtureValidCase;
    uint256[] public fixtureBase;

    function setUp() public virtual {
        loops = new LeanXmssReferenceHarness();
        isDeepProfile = LeanXmssVectors.eq(vm.envOr("FOUNDRY_PROFILE", string("default")), "deep");
        validPaths = LeanXmssVectors.validPaths();
        for (uint256 i; i < validPaths.length; i++) {
            for (uint256 b; b < 3; b++) {
                if (LeanXmssVectors.eq(validPaths[i], basePath(b))) fixtureBase.push(i);
            }
            if (isDeepProfile) fixtureValidCase.push(i);
        }
        assertEq(fixtureBase.length, 3, "fixtureBase count");
        if (!isDeepProfile) fixtureValidCase = fixtureBase;
        assertEq(
            fixtureValidCase.length,
            isDeepProfile ? LeanXmssVectors.VALID : 3,
            "fixtureValidCase count"
        );
    }

    function basePath(uint256 b) internal pure returns (string memory) {
        return [
            "verify/valid/leaf_00000000", "verify/valid/leaf_ffffffff", "verify/valid/leaf_a5c37e19"
        ][b];
    }

    function deep() internal view returns (bool) {
        return isDeepProfile;
    }

    // --- Verifier under test -----------------------------------------------------------------

    function verifies(
        bytes memory key,
        uint32 leaf,
        bytes memory message,
        bytes memory signature
    ) internal view virtual returns (bool);

    /// @notice Non-representable reason code (0 = representable, 1 = wrong key length, 2 = wrong msg length).
    function skipReason(bytes memory key, bytes memory message, bytes memory signature)
        internal
        pure
        virtual
        returns (uint8)
    {
        key;
        message;
        signature;
        return 0;
    }

    /// @notice Expected counts `(wrongKeyLen, wrongMsgLen)` of non-representable cases skipped in `suite`.
    function expectedSkippedByReason(string memory suite)
        internal
        pure
        virtual
        returns (uint256 wrongKeyLen, uint256 wrongMsgLen)
    {
        suite;
        return (0, 0);
    }

    function checkCase(LeanXmssVectors.Case memory listed, LeanXmssVectors.VerifyCase memory c)
        internal
        view
        virtual
    {
        bool accepted = verifies(c.publicKey, c.leafIndex, c.message, c.signature);
        assertEq(accepted, listed.output, listed.path);
    }

    // --- All 10 committed verification suites ------------------------------------------------

    function test_KnownAnswerCases() public view {
        replay("known_answer");
    }

    function test_ValidCases() public view {
        replay("valid");
    }

    function test_LeafIndexCases() public view {
        replay("leaf_index");
    }

    function test_CodewordCases() public view {
        replay("codeword");
    }

    function test_TamperedCases() public view {
        replay("tampered");
    }

    function test_TransplantCases() public view {
        replay("transplant");
    }

    function test_RootCases() public view {
        replay("root");
    }

    function test_LengthCases() public view {
        replay("length");
    }

    function test_DegenerateCases() public view {
        replay("degenerate");
    }

    function test_SharedKeyCases() public view {
        replay("shared_key");
    }

    function replay(string memory suite) internal view {
        LeanXmssVectors.Case[] memory list = LeanXmssVectors.casesOf(suite);
        assertGt(list.length, 0, suite);
        uint256 skippedKey;
        uint256 skippedMsg;
        for (uint256 i; i < list.length; i++) {
            uint8 reason = this.replayCase(list[i]);
            if (reason == 1) skippedKey++;
            else if (reason == 2) skippedMsg++;
            else assertEq(uint256(reason), 0, list[i].path);
        }
        (uint256 expKey, uint256 expMsg) = expectedSkippedByReason(suite);
        assertEq(skippedKey, expKey, string.concat(suite, ": wrong-key-len skips"));
        assertEq(skippedMsg, expMsg, string.concat(suite, ": wrong-msg-len skips"));
    }

    /// @notice Replays one vector in its own call frame to bound memory across large suites.
    ///         Returns 0 if executed, 1 if skipped for wrong key length, 2 if skipped for wrong msg length.
    function replayCase(LeanXmssVectors.Case calldata listed) external view returns (uint8 reason) {
        LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(listed.path);
        assertEq(c.output, listed.output, listed.path);
        assertEq(c.leafIndex, listed.leaf, listed.path);
        reason = skipReason(c.publicKey, c.message, c.signature);
        if (reason != 0) {
            assertEq(listed.fails, LeanXmssVectors.SIZE, listed.path);
            return reason;
        }
        checkCase(listed, c);
        return 0;
    }

    // --- Exhaustive signature size rejection -------------------------------------------------

    /// @notice Every signature length in `0..2500` except 2,260, plus `+256` and `+65,536` on
    ///         `last_sibling_zeros`, must be rejected.
    function test_RejectsEveryOtherSize() public view {
        LeanXmssVectors.VerifyCase memory c =
            LeanXmssVectors.load("verify/valid/last_sibling_zeros");
        bytes memory signature = bytes.concat(c.signature, new bytes(65536));
        for (uint256 size; size <= 2500; size++) {
            setLength(signature, size);
            if (verifies(c.publicKey, c.leafIndex, c.message, signature) != (size == SIGNATURE_LENGTH)) {
                revert(string.concat("signature of ", vm.toString(size), " bytes"));
            }
        }
        setLength(signature, SIGNATURE_LENGTH + 256);
        assertFalse(verifies(c.publicKey, c.leafIndex, c.message, signature), "+256 bytes");
        setLength(signature, SIGNATURE_LENGTH + 65536);
        assertFalse(verifies(c.publicKey, c.leafIndex, c.message, signature), "+65536 bytes");
    }

    function setLength(bytes memory data, uint256 size) internal pure {
        assembly ("memory-safe") {
            mstore(data, size)
        }
    }

    // --- Changed bits (18,752) and swapped parts (6,328) -------------------------------------

    function checkChangedBits(string memory path, bool every)
        internal
        view
        returns (uint256 changes)
    {
        LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(path);
        bytes memory key = c.publicKey;
        uint32 leaf = c.leafIndex;
        bytes memory message = c.message;
        bytes memory signature = c.signature;
        assertTrue(verifies(key, leaf, message, signature), path);
        for (uint256 bit; bit < BITS; bit++) {
            if (!every && !atAnEndOfItsPart(bit)) continue;
            if (verifiesWithChangedBit(key, leaf, message, signature, bit)) {
                revert(string.concat(path, " verifies with bit ", vm.toString(bit), " changed"));
            }
            changes++;
        }
        assertTrue(verifies(key, leaf, message, signature), path);
    }

    /// @notice Bit layout matches raw wire order:
    ///         `key (0..39) || BE32(leaf) (40..43) || message (44..83) || signature (84..2343)`.
    function verifiesWithChangedBit(
        bytes memory key,
        uint32 leaf,
        bytes memory message,
        bytes memory signature,
        uint256 bit
    ) internal view returns (bool accepted) {
        uint256 pos = bit / 8;
        uint8 bitInByte = uint8(bit % 8);
        bytes1 flip = bytes1(uint8(1 << bitInByte));
        if (pos < KEY_LENGTH) {
            key[pos] ^= flip;
            accepted = verifies(key, leaf, message, signature);
            key[pos] ^= flip;
            return accepted;
        }
        if (pos < KEY_LENGTH + 4) {
            uint32 leafBit = uint32(1) << uint32(8 * (3 - (pos - KEY_LENGTH)) + bitInByte);
            return verifies(key, leaf ^ leafBit, message, signature);
        }
        if (pos < KEY_LENGTH + 4 + MESSAGE_LENGTH) {
            uint256 mOff = pos - KEY_LENGTH - 4;
            message[mOff] ^= flip;
            accepted = verifies(key, leaf, message, signature);
            message[mOff] ^= flip;
            return accepted;
        }
        uint256 sOff = pos - KEY_LENGTH - 4 - MESSAGE_LENGTH;
        signature[sOff] ^= flip;
        accepted = verifies(key, leaf, message, signature);
        signature[sOff] ^= flip;
    }

    function atAnEndOfItsPart(uint256 bit) internal pure returns (bool) {
        uint256 pos = bit / 8;
        uint256 first;
        uint256 last;
        if (pos < 40) {
            first = pos - (pos % N);
            last = first + (N - 1);
        } else if (pos < 44) {
            first = 40;
            last = 43;
        } else if (pos < 84) {
            first = 44 + (pos - 44) - ((pos - 44) % N);
            last = first + (N - 1);
        } else {
            first = 84 + (pos - 84) - ((pos - 84) % N);
            last = first + (N - 1);
        }
        return (pos == first && bit % 8 == 0) || (pos == last && bit % 8 == 7);
    }

    function checkSwappedParts(string memory path, bool every)
        internal
        view
        returns (uint256 swaps)
    {
        LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(path);
        bytes memory key = c.publicKey;
        uint32 leaf = c.leafIndex;
        bytes memory message = c.message;
        bytes memory signature = c.signature;
        for (uint256 i; i < PARTS; i++) {
            for (uint256 j = i + 1; j < (every ? PARTS : i + 2) && j < PARTS; j++) {
                bool same = swapParts(signature, i, j);
                if (verifies(key, leaf, message, signature) != same) {
                    revert(string.concat(path, ": parts ", vm.toString(i), " and ", vm.toString(j)));
                }
                swapParts(signature, i, j);
                swaps++;
            }
        }
        assertTrue(verifies(key, leaf, message, signature), path);
    }

    function swapParts(bytes memory signature, uint256 i, uint256 j) internal pure returns (bool same) {
        same = true;
        for (uint256 k; k < N; k++) {
            uint256 a = LeanXmssBuilder.RANDOMIZER + N * i + k;
            uint256 b = LeanXmssBuilder.RANDOMIZER + N * j + k;
            if (signature[a] != signature[b]) same = false;
            (signature[a], signature[b]) = (signature[b], signature[a]);
        }
    }

    // --- Differential fuzz builders ----------------------------------------------------------

    function openWithPath(LeanXmssBuilder.OneTimeKey memory otk, bytes memory message, bytes32 seed)
        internal
        view
        returns (bytes memory key, bytes memory signature)
    {
        bytes memory path = LeanXmssBuilder.pathOf(seed);
        bytes20 reached = LeanXmssBuilder.foldPath(otk, path);
        key = LeanXmssBuilder.keyOf(reached, otk.parameter);
        bytes20 randomizer = LeanXmssBuilder.search(
            otk.parameter, reached, otk.leaf, message, seed, LeanXmssBuilder.TARGET_SUM
        );
        bytes20 digest = loops.messageDigest(randomizer, otk.parameter, reached, otk.leaf, message);
        signature = LeanXmssBuilder.openSignature(otk, randomizer, digest, path);
    }

    function checkNewSignatureFromAValidCase(uint256 which, bytes32 seed) internal view {
        LeanXmssVectors.VerifyCase memory c =
            LeanXmssVectors.load(validPaths[which % validPaths.length]);
        bytes memory mutated = bytes.concat(c.signature);
        LeanXmssBuilder.fill(
            mutated, LeanXmssBuilder.VALUES, LeanXmssBuilder.SIBLINGS, keccak256(abi.encode(seed, "values"))
        );
        assertFalse(verifies(c.publicKey, c.leafIndex, c.message, mutated));
        mutated = bytes.concat(c.signature);
        LeanXmssBuilder.fill(
            mutated,
            LeanXmssBuilder.SIBLINGS,
            SIGNATURE_LENGTH,
            keccak256(abi.encode(seed, "siblings"))
        );
        assertFalse(verifies(c.publicKey, c.leafIndex, c.message, mutated));

        LeanXmssBuilder.OneTimeKey memory otk = LeanXmssBuilder.buildOneTime(
            LeanXmssBuilder.parameterOf(c.publicKey), c.leafIndex, seed
        );
        bytes memory prevKey;
        for (uint256 round; round < 2; round++) {
            bytes32 roundSeed = keccak256(abi.encode(seed, round));
            (bytes memory key, bytes memory signature) = openWithPath(otk, c.message, roundSeed);
            if (round > 0) assertFalse(verifies(prevKey, c.leafIndex, c.message, signature));
            assertTrue(verifies(key, c.leafIndex, c.message, signature));
            checkAChangedBit(key, c.leafIndex, c.message, signature, keccak256(abi.encode(roundSeed, "bit")));
            prevKey = key;
        }
    }

    function buildCase(
        bytes20 parameter,
        uint32 leaf,
        bytes memory message,
        bytes32 seed,
        uint256 sum
    )
        internal
        view
        returns (bytes memory key, bytes memory signature, bytes20 digest, bytes20 reached)
    {
        LeanXmssBuilder.OneTimeKey memory otk = LeanXmssBuilder.buildOneTime(parameter, leaf, seed);
        bytes memory path = LeanXmssBuilder.pathOf(seed);
        reached = LeanXmssBuilder.foldPath(otk, path);
        key = LeanXmssBuilder.keyOf(reached, parameter);
        bytes20 randomizer = sum != 0
            ? LeanXmssBuilder.search(parameter, reached, leaf, message, seed, sum)
            : bytes20(seed);
        digest = loops.messageDigest(randomizer, parameter, reached, leaf, message);
        signature = LeanXmssBuilder.openSignature(otk, randomizer, digest, path);
    }

    function checkNewSignatureAtAnyLeaf(uint32 leaf, uint8 shape, bytes32 seed) internal view {
        uint32 runLeaf = leafOfRun(leaf, shape);
        bytes memory message = LeanXmssBuilder.messageOf(seed);
        (bytes memory key, bytes memory signature,,) = buildCase(
            parameterOfRun(shape, seed),
            runLeaf,
            message,
            seed,
            LeanXmssBuilder.TARGET_SUM
        );
        assertTrue(verifies(key, runLeaf, message, signature));
        checkAChangedBit(key, runLeaf, message, signature, seed);
    }

    function checkDigestThatIsNotACodeword(uint32 leaf, uint8 shape, uint8 kind, bytes32 seed)
        internal
        view
    {
        uint32 runLeaf = leafOfRun(leaf, shape);
        bytes memory message = LeanXmssBuilder.messageOf(seed);
        uint256 sum = [uint256(159), 161, 0][kind % 3];
        (bytes memory key, bytes memory signature, bytes20 digest, bytes20 reached) =
            buildCase(parameterOfRun(shape, seed), runLeaf, message, seed, sum);
        uint256[80] memory ds = loops.digits(digest);
        uint256 found;
        for (uint256 i; i < ds.length; i++) {
            found += ds[i];
        }
        vm.assume(found != LeanXmssBuilder.TARGET_SUM);
        if (sum != 0) assertEq(found, sum);
        (bool codeword, bytes20 checkedRoot) = loops.root(key, runLeaf, message, signature);
        assertFalse(codeword);
        assertEq(checkedRoot, reached);
        assertFalse(verifies(key, runLeaf, message, signature));
    }

    function checkRandomBytes(uint32 leaf, uint8 kind, bytes32 seed) internal view {
        uint256 size = SIGNATURE_LENGTH;
        if (kind % 3 == 0) size = uint256(keccak256(abi.encode(seed, "size"))) % 2801;
        uint32 runLeaf = kind % 3 == 2 ? 0 : leaf;
        bytes memory signature = new bytes(size);
        LeanXmssBuilder.fill(signature, 0, size, seed);
        bytes memory key = new bytes(KEY_LENGTH);
        LeanXmssBuilder.fill(key, 0, KEY_LENGTH, keccak256(abi.encode(seed, "key")));
        bytes memory message = new bytes(MESSAGE_LENGTH);
        LeanXmssBuilder.fill(message, 0, MESSAGE_LENGTH, keccak256(abi.encode(seed, "message")));
        assertFalse(loops.verify(key, runLeaf, message, signature));
        assertFalse(verifies(key, runLeaf, message, signature));
    }

    function checkAChangedBit(
        bytes memory key,
        uint32 leaf,
        bytes memory message,
        bytes memory signature,
        bytes32 seed
    ) internal view {
        uint256 bit = uint256(keccak256(abi.encode(seed, "changed bit"))) % BITS;
        assertFalse(verifiesWithChangedBit(key, leaf, message, signature, bit));
    }

    function leafOfRun(uint32 leaf, uint8 shape) internal pure returns (uint32) {
        uint256 kind = shape % 8;
        if (kind == 0) return 0;
        if (kind == 1) return uint32(1 << (leaf % 32));
        if (kind == 2) return ~uint32(1 << (leaf % 32));
        if (kind == 3) return uint32((uint256(1) << (1 + leaf % 32)) - 1);
        if (kind == 4) return leaf & ((leaf << 16) | (leaf >> 16));
        if (kind == 5) return leaf | ((leaf << 16) | (leaf >> 16));
        return leaf;
    }

    function parameterOfRun(uint8 shape, bytes32 seed) internal pure returns (bytes20) {
        if (shape >> 4 == 0) return bytes20(0);
        if (shape >> 4 == 1) return bytes20(type(uint160).max);
        return bytes20(keccak256(abi.encode(seed, "parameter")));
    }

    // --- Manifest-validated consecutive-leaf sweep verification ------------------------------

    struct Swept {
        uint256 signatures;
        bytes key;
        uint256 leastGas;
        uint256 mostGas;
    }

    /// @notice Verifies every signature in the sweep directory named by `LEANXMSS_SWEEP`.
    ///         Requires `<dir>/manifest.json` listing exact `(dir, first, count)` windows,
    ///         enforces exact directory inventory (no symlinks or extra entries), exact shard
    ///         names `0.bin..ceil(count/256)-1.bin`, exact per-shard byte sizes, exact absolute
    ///         `BE32(e)` leaf matching `first + offset`, and per-window key consistency.
    function test_Sweep() public {
        string memory dir = vm.envOr("LEANXMSS_SWEEP", string(""));
        vm.skip(bytes(dir).length == 0);

        string memory manifestPath = string.concat(dir, "/manifest.json");
        assertTrue(vm.isFile(manifestPath), "missing sweep manifest.json");
        string memory manifest = vm.readFile(manifestPath);
        assertEq(vm.parseJsonUint(manifest, ".version"), 1, "sweep manifest version");
        uint256 windowCount = vm.parseJsonArrayLength(manifest, ".windows");
        assertGt(windowCount, 0, "empty sweep manifest");

        // Top-level directory must contain ONLY `manifest.json` and the `windowCount` real window dirs.
        Vm.DirEntry[] memory topEntries = vm.readDir(dir);
        uint256 dirCount;
        uint256 manifestCount;
        for (uint256 i; i < topEntries.length; i++) {
            assertFalse(topEntries[i].isSymlink, topEntries[i].path);
            if (topEntries[i].isDir) {
                dirCount++;
            } else {
                assertTrue(endsWith(topEntries[i].path, "/manifest.json"), topEntries[i].path);
                manifestCount++;
            }
        }
        assertEq(manifestCount, 1, "expected exactly one manifest.json");
        assertEq(dirCount, windowCount, "sweep window directory count mismatch");

        Swept memory all;
        all.leastGas = type(uint256).max;
        bytes32[] memory seenDirs = new bytes32[](windowCount);
        for (uint256 w; w < windowCount; w++) {
            string memory wKey = string.concat(".windows[", vm.toString(w), "]");
            string memory wDir = vm.parseJsonString(manifest, string.concat(wKey, ".dir"));
            uint256 expectedFirst = vm.parseJsonUint(manifest, string.concat(wKey, ".first"));
            uint256 expectedCount = vm.parseJsonUint(manifest, string.concat(wKey, ".count"));
            assertGt(bytes(wDir).length, 0, "empty window dir");
            assertGt(expectedCount, 0, "zero window count");
            assertLe(expectedFirst, type(uint32).max, "window first overflow");
            assertLe(expectedCount, (uint256(1) << 32) - expectedFirst, "window end overflow");

            bytes32 dh = keccak256(bytes(wDir));
            for (uint256 prev; prev < w; prev++) {
                assertTrue(seenDirs[prev] != dh, string.concat("duplicate window dir ", wDir));
            }
            seenDirs[w] = dh;

            Swept memory window =
                sweepWindow(string.concat(dir, "/", wDir), expectedFirst, expectedCount);
            all.signatures += window.signatures;
            if (window.leastGas < all.leastGas) all.leastGas = window.leastGas;
            if (window.mostGas > all.mostGas) all.mostGas = window.mostGas;
        }
        emit log_named_uint("windows", windowCount);
        emit log_named_uint("signatures", all.signatures);
        emit log_named_uint("least gas of a verification", all.leastGas);
        emit log_named_uint("most gas of a verification", all.mostGas);
    }

    function sweepWindow(string memory dir, uint256 expectedFirst, uint256 expectedCount)
        internal
        returns (Swept memory window)
    {
        uint256 expectedShards = (expectedCount + SWEEP_FILE_LEAVES - 1) / SWEEP_FILE_LEAVES;
        Vm.DirEntry[] memory entries = vm.readDir(dir);
        assertEq(entries.length, expectedShards, string.concat(dir, ": unexpected shard count"));
        for (uint256 i; i < entries.length; i++) {
            assertFalse(entries[i].isDir, entries[i].path);
            assertFalse(entries[i].isSymlink, entries[i].path);
        }

        window.leastGas = type(uint256).max;
        for (uint256 file; file < expectedShards; file++) {
            string memory path = string.concat(dir, "/", vm.toString(file), ".bin");
            assertTrue(vm.isFile(path), string.concat("missing shard ", path));
            uint256 remaining = expectedCount - file * SWEEP_FILE_LEAVES;
            uint256 expectedRecs = remaining < SWEEP_FILE_LEAVES ? remaining : SWEEP_FILE_LEAVES;
            uint256 shardFirst = expectedFirst + file * SWEEP_FILE_LEAVES;
            Swept memory part = this.runSweepFile(path, shardFirst, expectedRecs);
            if (file == 0) window.key = part.key;
            assertEq(part.key, window.key, "key changed inside sweep window");
            window.signatures += part.signatures;
            if (part.leastGas < window.leastGas) window.leastGas = part.leastGas;
            if (part.mostGas > window.mostGas) window.mostGas = part.mostGas;
        }
        assertEq(window.signatures, expectedCount, "window signature count mismatch");
        emit log_named_string(
            "leaves",
            string.concat(
                vm.toString(abi.encodePacked(uint32(expectedFirst))),
                " to ",
                vm.toString(abi.encodePacked(uint32(expectedFirst + expectedCount - 1)))
            )
        );
    }

    function runSweepFile(string memory path, uint256 expectedFirst, uint256 expectedRecords)
        external
        view
        returns (Swept memory)
    {
        return this.runSweepInputs(vm.readFileBinary(path), expectedFirst, expectedRecords);
    }

    function runSweepInputs(
        bytes calldata inputs,
        uint256 expectedFirst,
        uint256 expectedRecords
    ) external view returns (Swept memory part) {
        assertEq(inputs.length, expectedRecords * SWEEP_INPUT, "unexpected sweep shard byte length");
        part.signatures = expectedRecords;
        part.key = inputs[:KEY_LENGTH];
        part.leastGas = type(uint256).max;
        for (uint256 i; i < expectedRecords; i++) {
            bytes calldata rec = inputs[i * SWEEP_INPUT:(i + 1) * SWEEP_INPUT];
            assertEq(rec[:KEY_LENGTH], part.key, "sweep key mismatch within shard");
            uint32 leaf = uint32(bytes4(rec[KEY_LENGTH:KEY_LENGTH + 4]));
            assertEq(uint256(leaf), expectedFirst + i, "sweep leaf mismatch");
            assertTrue(
                verifies(
                    part.key,
                    leaf,
                    rec[KEY_LENGTH + 4:KEY_LENGTH + 4 + MESSAGE_LENGTH],
                    rec[KEY_LENGTH + 4 + MESSAGE_LENGTH:]
                )
            );
            uint256 gas = vm.lastFrameGas().gasTotalUsed;
            if (gas < part.leastGas) part.leastGas = gas;
            if (gas > part.mostGas) part.mostGas = gas;
        }
    }

    function endsWith(string memory text, string memory suffix) internal pure returns (bool) {
        bytes memory a = bytes(text);
        bytes memory s = bytes(suffix);
        if (a.length < s.length) return false;
        for (uint256 i; i < s.length; i++) {
            if (a[a.length - s.length + i] != s[i]) return false;
        }
        return true;
    }
}

/// @notice Interface for dynamic-bytes Solidity reference verifier harnesses.
interface DynamicVerifier {
    function verify(
        bytes calldata publicKey,
        uint32 leafIndex,
        bytes calldata message,
        bytes calldata signature
    ) external view returns (bool);
}

/// @notice Additional conformance checks for dynamic-ABI verifiers (`LeanXmssReference`):
///         arbitrary key/message sizes and arbitrary calldata dynamic offsets.
abstract contract SolidityVerifierConformance is VerifierConformance {
    address internal verifier;

    function verifies(
        bytes memory key,
        uint32 leaf,
        bytes memory message,
        bytes memory signature
    ) internal view virtual override returns (bool) {
        return DynamicVerifier(verifier).verify(key, leaf, message, signature);
    }

    function test_RejectsOtherKeyAndMessageSizes() public view {
        LeanXmssVectors.VerifyCase memory pkCase =
            LeanXmssVectors.load("verify/valid/parameter_zeros");
        bytes memory key = bytes.concat(pkCase.publicKey, new bytes(65536));
        for (uint256 size; size <= 100; size++) {
            setLength(key, size);
            if (verifies(key, pkCase.leafIndex, pkCase.message, pkCase.signature) != (size == KEY_LENGTH)) {
                revert(string.concat("public key of ", vm.toString(size), " bytes"));
            }
        }
        setLength(key, KEY_LENGTH + 256);
        assertFalse(verifies(key, pkCase.leafIndex, pkCase.message, pkCase.signature));
        setLength(key, KEY_LENGTH + 65536);
        assertFalse(verifies(key, pkCase.leafIndex, pkCase.message, pkCase.signature));

        LeanXmssVectors.VerifyCase memory msgCase =
            LeanXmssVectors.load("verify/valid/message_zeros");
        bytes memory message = bytes.concat(msgCase.message, new bytes(65536));
        for (uint256 size; size <= 100; size++) {
            setLength(message, size);
            if (verifies(msgCase.publicKey, msgCase.leafIndex, message, msgCase.signature) != (size == MESSAGE_LENGTH)) {
                revert(string.concat("message of ", vm.toString(size), " bytes"));
            }
        }
        setLength(message, MESSAGE_LENGTH + 256);
        assertFalse(verifies(msgCase.publicKey, msgCase.leafIndex, message, msgCase.signature));
        setLength(message, MESSAGE_LENGTH + 65536);
        assertFalse(verifies(msgCase.publicKey, msgCase.leafIndex, message, msgCase.signature));
    }

    function test_TheAnswerDoesNotDependOnThePlaceInTheCalldata() public view {
        string[2] memory paths = [
            "verify/valid/leaf_ffffffff", "verify/known_answer/verify_reject_last_path_node"
        ];
        bytes memory ones = filler(100);
        for (uint256 p; p < paths.length; p++) {
            LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(paths[p]);
            for (uint256 pad; pad <= 40; pad++) {
                assertEq(
                    verifiesAt(c, KEY_LENGTH, MESSAGE_LENGTH, SIGNATURE_LENGTH, pad, ""),
                    c.output,
                    paths[p]
                );
                assertEq(
                    verifiesAt(c, KEY_LENGTH, MESSAGE_LENGTH, SIGNATURE_LENGTH, pad, ones),
                    c.output,
                    paths[p]
                );
            }
        }
    }

    function test_RejectsAnotherSizeWhateverFollowsInTheCalldata() public view {
        LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load("verify/valid/leaf_ffffffff");
        for (uint256 pad = 1; pad <= 33; pad += 16) {
            assertTrue(verifiesAt(c, KEY_LENGTH, MESSAGE_LENGTH, SIGNATURE_LENGTH, pad, ""));
            assertFalse(verifiesAt(c, KEY_LENGTH - 1, MESSAGE_LENGTH, SIGNATURE_LENGTH, pad, ""));
            assertFalse(verifiesAt(c, KEY_LENGTH + 1, MESSAGE_LENGTH, SIGNATURE_LENGTH, pad, ""));
            assertFalse(verifiesAt(c, KEY_LENGTH, MESSAGE_LENGTH - 1, SIGNATURE_LENGTH, pad, ""));
            assertFalse(verifiesAt(c, KEY_LENGTH, MESSAGE_LENGTH + 1, SIGNATURE_LENGTH, pad, ""));
            assertFalse(verifiesAt(c, KEY_LENGTH, MESSAGE_LENGTH, SIGNATURE_LENGTH - 1, pad, ""));
            assertFalse(verifiesAt(c, KEY_LENGTH, MESSAGE_LENGTH, SIGNATURE_LENGTH - 1, pad, filler(64)));
            assertFalse(verifiesAt(c, KEY_LENGTH, MESSAGE_LENGTH, SIGNATURE_LENGTH + 1, pad, hex"00"));
            assertFalse(verifiesAt(c, KEY_LENGTH, MESSAGE_LENGTH, SIGNATURE_LENGTH + 1, pad, filler(64)));
        }
    }

    function verifiesAt(
        LeanXmssVectors.VerifyCase memory c,
        uint256 keySize,
        uint256 msgSize,
        uint256 sigSize,
        uint256 pad,
        bytes memory tail
    ) internal view returns (bool) {
        bytes memory data;
        {
            uint256 keyOffset = 0x80 + pad;
            uint256 msgOffset = keyOffset + 0x20 + c.publicKey.length + pad;
            uint256 sigOffset = msgOffset + 0x20 + c.message.length + pad;
            data = abi.encodePacked(
                DynamicVerifier.verify.selector,
                keyOffset,
                uint256(c.leafIndex),
                msgOffset,
                sigOffset
            );
        }
        bytes memory padding = filler(pad);
        data = bytes.concat(
            data,
            abi.encodePacked(padding, keySize, c.publicKey),
            abi.encodePacked(padding, msgSize, c.message),
            abi.encodePacked(padding, sigSize, c.signature, tail)
        );
        (bool ok, bytes memory answer) = verifier.staticcall(data);
        assertTrue(ok);
        return abi.decode(answer, (bool));
    }

    function filler(uint256 size) internal pure returns (bytes memory ones) {
        ones = new bytes(size);
        for (uint256 i; i < size; i++) {
            ones[i] = 0xff;
        }
    }
}
