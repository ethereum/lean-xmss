// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {LeanXmssBuilder} from "./LeanXmssBuilder.sol";
import {LeanXmssVectors} from "./LeanXmssVectors.sol";
import {VerifierConformance} from "./VerifierConformance.sol";

/// @notice Exact gas-model conformance against `./gas.json` across all 235 valid vectors,
///         plus shared calibrated EIP-150 gas-starvation checks.
/// @dev Separates callee frame gas (`vm.lastFrameGas().gasTotalUsed`), warm call gas (`frame + 100`),
///      and fixed host-overhead deltas for guarded embedded hosts (`builder`, `validator`, `dirty_pad`).
///      Validates exact source array lengths and non-null `int256` entries on all `digit_costs` runs.
abstract contract GasModelConformance is VerifierConformance {
    uint256 internal constant WARM_CALL_GAS = 100;

    uint256 internal gasModelBase;
    uint256 internal warmGasBound;
    uint256 internal frameGasBound;
    int256[4][80] internal digitCosts;

    /// @notice Section name inside `./gas.json` (`"standalone"` or `"embedded"`).
    function gasJsonSection() internal pure virtual returns (string memory);

    /// @notice Target address + calldata encoder for shared calibrated gas starvation tests.
    function starvationTarget() internal view virtual returns (address);
    function starvationCalldata(LeanXmssVectors.VerifyCase memory c)
        internal
        pure
        virtual
        returns (bytes memory);

    /// @notice Fixed frame-gas overhead over the `./gas.json` baseline (0 for `standalone` and `raw`,
    ///         `2313` for `builder`/`validator`, `2337` for `dirty_pad`).
    function expectedHostOverhead() internal pure virtual returns (uint256) {
        return 0;
    }

    /// @notice Executes the target verifier directly in a single `staticcall` so `vm.lastFrameGas()`
    ///         immediately reflects its exact callee frame gas (no intervening calls or logging).
    function callForFrameGas(LeanXmssVectors.VerifyCase memory c) internal view virtual returns (bool);

    /// @notice Optional paired baseline call for guarded hosts (returns `raw` frame gas on the same case).
    function pairedBaselineFrameGas(LeanXmssVectors.VerifyCase memory)
        internal
        view
        virtual
        returns (uint256)
    {
        return 0;
    }

    function setUp() public virtual override {
        super.setUp();
        loadGasModel();
    }

    function loadGasModel() internal {
        string memory raw = vm.readFile("./gas.json");
        string memory sec = string.concat(".", gasJsonSection());
        string memory dcPath = string.concat(sec, ".execution_gas_model.digit_costs");

        warmGasBound = vm.parseJsonUint(raw, string.concat(sec, ".execution_gas"));
        frameGasBound = vm.parseJsonUint(raw, string.concat(sec, ".runtime_gas"));
        assertEq(warmGasBound, frameGasBound + WARM_CALL_GAS, "warm vs runtime gas bound");

        gasModelBase = vm.parseJsonUint(raw, string.concat(sec, ".execution_gas_model.base"));
        uint256 runCount = vm.parseJsonArrayLength(raw, dcPath);
        assertGt(runCount, 0, "empty digit_costs");
        this.checkDigitCostsProjections(raw, dcPath, runCount);

        uint256 nextChain;
        for (uint256 r; r < runCount; r++) {
            string memory rPath = string.concat(dcPath, "[", vm.toString(r), "]");
            assertEq(vm.parseJsonArrayLength(raw, string.concat(rPath, ".chains")), 2, "chains len");
            assertEq(vm.parseJsonArrayLength(raw, string.concat(rPath, ".costs")), 4, "costs len");
            // Explicit scalar reads reject JSON `null` coerced to 0 in array decoding.
            uint256 lo = vm.parseJsonUint(raw, string.concat(rPath, ".chains[0]"));
            uint256 hi = vm.parseJsonUint(raw, string.concat(rPath, ".chains[1]"));
            assertEq(lo, nextChain, "non-contiguous digit_costs range");
            assertLe(lo, hi, "inverted digit_costs range");

            int256[4] memory row;
            for (uint256 d; d < 4; d++) {
                row[d] = vm.parseJsonInt(raw, string.concat(rPath, ".costs[", vm.toString(d), "]"));
            }
            assertEq(row[0], int256(0), "digit 0 cost must be normalized to 0");
            for (uint256 ch = lo; ch <= hi; ch++) {
                assertLt(ch, 80, "chain index >= 80");
                for (uint256 d; d < 4; d++) {
                    digitCosts[ch][d] = row[d];
                }
            }
            nextChain = hi + 1;
        }
        assertEq(nextChain, 80, "digit_costs did not cover all 80 chains");
        checkWorstDigits(raw, sec);
    }

    function checkDigitCostsProjections(string calldata raw, string calldata dcPath, uint256 runCount)
        external
        pure
    {
        uint256[][] memory chainRanges =
            abi.decode(vm.parseJson(raw, string.concat(dcPath, "[*].chains")), (uint256[][]));
        int256[][] memory runCosts =
            abi.decode(vm.parseJson(raw, string.concat(dcPath, "[*].costs")), (int256[][]));
        assertEq(chainRanges.length, runCount, "digit_costs chains length mismatch");
        assertEq(runCosts.length, runCount, "digit_costs costs length mismatch");
    }

    function checkWorstDigits(string memory raw, string memory sec) private view {
        // Verify worst_digits from gas.json reproduces the exact warm bound.
        string memory worstStr =
            vm.parseJsonString(raw, string.concat(sec, ".execution_gas_model.worst_digits"));
        bytes memory wb = bytes(worstStr);
        assertEq(wb.length, 80, "worst_digits length");
        uint256[80] memory worstDigits;
        uint256 digitSum;
        for (uint256 i; i < 80; i++) {
            uint256 d = uint8(wb[i]) - uint8(bytes1("0"));
            assertLt(d, 4, "worst_digits entry >= 4");
            worstDigits[i] = d;
            digitSum += d;
        }
        assertEq(digitSum, LeanXmssBuilder.TARGET_SUM, "worst_digits sum");
        assertEq(modelWarmGas(worstDigits), warmGasBound, "worst_digits warm bound");
    }

    function modelWarmGas(uint256[80] memory digits) internal view returns (uint256) {
        int256 total = int256(gasModelBase);
        for (uint256 ch; ch < 80; ch++) {
            total += digitCosts[ch][digits[ch]];
        }
        assertGt(total, int256(WARM_CALL_GAS), "invalid non-positive model gas");
        return uint256(total);
    }

    /// @notice Checks exact gas-model conformance across all 235 valid vectors.
    function test_GasOfAValidCaseIsWhatTheModelGives() public view {
        uint256 overhead = expectedHostOverhead();
        for (uint256 i; i < validPaths.length; i++) {
            (uint256 frameGas, uint256 baselineGas, uint256[80] memory ds) =
                this.measureValidCase(validPaths[i]);
            uint256 expectedWarm = modelWarmGas(ds);
            if (overhead == 0) {
                assertEq(frameGas + WARM_CALL_GAS, expectedWarm, validPaths[i]);
                assertLe(frameGas, frameGasBound, validPaths[i]);
            } else {
                assertEq(baselineGas + WARM_CALL_GAS, expectedWarm, validPaths[i]);
                assertEq(frameGas, baselineGas + overhead, validPaths[i]);
                assertLe(frameGas, frameGasBound + overhead, validPaths[i]);
            }
        }
    }

    function measureValidCase(string calldata path)
        external
        view
        returns (uint256 frameGas, uint256 baselineGas, uint256[80] memory ds)
    {
        LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(path);
        bool ok = callForFrameGas(c);
        frameGas = vm.lastFrameGas().gasTotalUsed;
        assertTrue(ok, path);

        if (expectedHostOverhead() != 0) {
            baselineGas = pairedBaselineFrameGas(c);
        }

        ds = loops.digits(
            loops.messageDigest(
                LeanXmssBuilder.randomizerOf(c.signature),
                LeanXmssBuilder.parameterOf(c.publicKey),
                LeanXmssBuilder.rootOf(c.publicKey),
                c.leafIndex,
                c.message
            )
        );
    }

    /// @notice Calibrated gas starvation: every gas stipend `0..needed-1` fails with empty data;
    ///         exactly `needed` succeeds and returns 32-byte `1`, with ample EIP-150 headroom.
    function test_NeverAcceptsWithLessGasThanAVerificationTakes() public view {
        address target = starvationTarget();
        string[2] memory paths = ["verify/valid/leaf_00000000", "verify/valid/leaf_ffffffff"];
        for (uint256 p; p < paths.length; p++) {
            LeanXmssVectors.VerifyCase memory c = LeanXmssVectors.load(paths[p]);
            bytes memory cd = starvationCalldata(c);
            assertTrue(callForFrameGas(c), paths[p]);
            uint256 needed = vm.lastFrameGas().gasTotalUsed;
            assertGt(gasleft(), needed * 64, "insufficient EIP-150 headroom");
            for (uint256 g; g < needed; g++) {
                (bool ok, bytes memory out) = target.staticcall{gas: g}(cd);
                if (ok || out.length != 0) {
                    revert(string.concat(paths[p], " unexpected result at gas ", vm.toString(g)));
                }
            }
            (bool accepted, bytes memory word) = target.staticcall{gas: needed}(cd);
            assertTrue(accepted, paths[p]);
            assertEq(word, abi.encode(uint256(1)), paths[p]);
        }
    }
}
