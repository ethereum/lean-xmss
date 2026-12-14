// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {TestBase} from "./TestBase.sol";
import {LeanXmssBuilder} from "./LeanXmssBuilder.sol";
import {LeanXmssReferenceHarness} from "./LeanXmssReferenceHarness.sol";

/// @notice Exhaustive codeword predicate conformance (`0..240` in 8 shapes, all 800 single-digit
///         perturbations, 4 equal-digit digests, and fuzzed digests).
abstract contract CodewordCheckConformance is TestBase {
    uint256 internal constant TARGET_SUM = LeanXmssBuilder.TARGET_SUM;

    LeanXmssReferenceHarness internal loops;

    function setUp() public virtual {
        loops = new LeanXmssReferenceHarness();
    }

    function isCodeword(bytes20 digest) internal view virtual returns (bool);

    function checkDigest(uint8[80] memory ds) internal view {
        bytes20 digest = LeanXmssBuilder.digestOf(ds);
        uint256[80] memory read = loops.digits(digest);
        uint256 sum;
        for (uint256 i; i < ds.length; i++) {
            assertEq(read[i], ds[i]);
            sum += read[i];
        }
        assertEq(isCodeword(digest), sum == TARGET_SUM, vm.toString(bytes32(digest)));
    }

    /// @notice Every sum `0..240` in 8 shapes (4 digit placement orders x packed/spread).
    function test_EverySum() public view {
        for (uint256 sum; sum <= 240; sum++) {
            for (uint256 order; order < 4; order++) {
                uint8[80] memory filled;
                uint8[80] memory spread;
                for (uint256 k; k < sum; k++) {
                    filled[LeanXmssBuilder.placeOf(order, k / 3)]++;
                    spread[LeanXmssBuilder.placeOf(order, k % 80)]++;
                }
                checkDigest(filled);
                checkDigest(spread);
            }
        }
    }

    /// @notice Each of the 80 digits at every value `0..3` in a codeword (320), plus every in-range
    ///         `±1` perturbation (480) -> 800 probes total.
    function test_EachDigitAtEachValue() public view {
        uint256 probes;
        for (uint256 i; i < 80; i++) {
            for (uint8 value; value < 4; value++) {
                uint8[80] memory ds;
                ds[i] = value;
                uint256 left = TARGET_SUM - value;
                for (uint256 k = 1; left > 0; k++) {
                    uint8 take = left >= 3 ? 3 : uint8(left);
                    ds[(i + k) % 80] = take;
                    left -= take;
                }
                checkDigest(ds);
                assertTrue(isCodeword(LeanXmssBuilder.digestOf(ds)));
                probes++;
                if (value < 3) {
                    ds[i] = value + 1;
                    assertFalse(isCodeword(LeanXmssBuilder.digestOf(ds)));
                    probes++;
                }
                if (value > 0) {
                    ds[i] = value - 1;
                    assertFalse(isCodeword(LeanXmssBuilder.digestOf(ds)));
                    probes++;
                }
            }
        }
        assertEq(probes, 800);
    }

    /// @notice All four equal-digit digests (sums 0, 80, 160, 240; value 2 hits T = 160).
    function test_EqualDigits() public view {
        for (uint8 value; value < 4; value++) {
            uint8[80] memory ds;
            for (uint256 i; i < ds.length; i++) {
                ds[i] = value;
            }
            checkDigest(ds);
            assertEq(isCodeword(LeanXmssBuilder.digestOf(ds)), uint256(value) * 80 == TARGET_SUM);
        }
    }

    function testFuzz_AnyDigest(bytes20 digest, uint256 seed) public view {
        uint256[80] memory read = loops.digits(digest);
        uint8[80] memory ds;
        uint256 sum;
        for (uint256 i; i < ds.length; i++) {
            ds[i] = uint8(read[i]);
            sum += read[i];
        }
        assertEq(LeanXmssBuilder.digestOf(ds), digest);
        checkDigest(ds);
        for (uint256 k; sum != TARGET_SUM; k++) {
            uint256 i = uint256(keccak256(abi.encode(seed, k))) % 80;
            if (sum < TARGET_SUM && ds[i] < 3) (ds[i], sum) = (ds[i] + 1, sum + 1);
            if (sum > TARGET_SUM && ds[i] > 0) (ds[i], sum) = (ds[i] - 1, sum - 1);
        }
        checkDigest(ds);
        assertTrue(isCodeword(LeanXmssBuilder.digestOf(ds)));
    }
}
