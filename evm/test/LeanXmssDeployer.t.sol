// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {ILeanXmss} from "../src/ILeanXmss.sol";
import {LeanXmss} from "../src/LeanXmss.sol";
import {ReplayRunner} from "./helpers/ReplayRunner.sol";
import {VmLib} from "./helpers/Vm.sol";

/// @notice Complements `LeanXmss.t.sol` with positive payable-control constructor checks,
///         duplicate `CREATE2` salt rejection, exact `InvalidVerifierCodehash` payload verification,
///         malformed ABI test doubles, and dirty caller free-memory hygiene.
contract LeanXmssDeployerTest is ReplayRunner {
    bytes internal validPk;
    bytes internal validMsg;
    bytes internal validSig;

    function setUp() public {
        initControls();
        ReplayRecord[] memory recs = loadReplayBatch("../vectors/verify/corpus.bin");
        (validPk, validMsg, validSig) = decodeVerifyArgs(findRecord(recs, "valid/leaf_01020304"));
    }

    function requireValidExternal(address addr) external view returns (ILeanXmss) {
        return LeanXmss.requireValidVerifier(addr);
    }

    function verifyInterfaceExternal(address target, bytes memory pk, bytes memory message, bytes memory sig)
        external
        pure
        returns (bool)
    {
        return ILeanXmss(target).verify(pk, message, sig);
    }

    function test_nonPayableConstructorWithPositiveControlAndDuplicateCreate2() public {
        bytes memory committedInit = VmLib.vm.parseBytes(VmLib.vm.readFile("bytecode/leanxmss_initcode.hex"));
        VmLib.vm.deal(address(this), 5 ether);

        // Positive control: a 1-byte STOP payable initcode succeeds with ETH endowment.
        bytes memory payableInit = hex"6001600a5f3960015ff300";
        address payableCtrl;
        assembly {
            payableCtrl := create(1, add(payableInit, 32), mload(payableInit))
        }
        require(payableCtrl != address(0) && payableCtrl.balance == 1, "payable ctor control failed");

        // Non-payable `ctor.eas` must fail cleanly on any nonzero ETH endowment.
        uint256[2] memory values = [uint256(1), 1 ether];
        for (uint256 i = 0; i < values.length; i++) {
            uint256 val = values[i];
            address funded;
            assembly {
                funded := create(val, add(committedInit, 32), mload(committedInit))
            }
            require(funded == address(0), "non-payable ctor accepted ETH endowment");
        }

        // Duplicate CREATE2 salt must fail cleanly (return address(0)).
        bytes32 salt = keccak256("leanXMSS-create2-deployer-test");
        address first;
        address duplicate;
        assembly {
            first := create2(0, add(committedInit, 32), mload(committedInit), salt)
            duplicate := create2(0, add(committedInit, 32), mload(committedInit), salt)
        }
        require(LeanXmss.isValidVerifier(first) && duplicate == address(0), "CREATE2 duplicate salt check failed");
        require(ILeanXmss(first).verify(validPk, validMsg, validSig), "CREATE2 verifier rejected valid sig");
    }

    function test_exactErrorPayloadMalformedDoublesAndDirtyCallerMemory() public {
        ILeanXmss verifier = deployVerifier();

        // Exact InvalidVerifierCodehash(addr, actual, expected) payload check.
        address wrong = address(this);
        try this.requireValidExternal(wrong) {
            revert("requireValidVerifier accepted wrong contract");
        } catch (bytes memory err) {
            bytes memory expectedErr = abi.encodeWithSelector(
                LeanXmss.InvalidVerifierCodehash.selector, wrong, wrong.codehash, LeanXmss.RUNTIME_CODEHASH
            );
            require(keccak256(err) == keccak256(expectedErr), "InvalidVerifierCodehash payload mismatch");
        }

        // Malformed test doubles: empty EOA, 31-byte short return, and non-boolean word `2`.
        address[3] memory badTargets = [
            address(0x000000000000000000000000000000000000dEaD),
            deployRaw(hex"6004600a5f3960045ff3601f5ff3"),
            deployRaw(hex"6008600a5f3960085ff360025f5260205ff3")
        ];
        for (uint256 i = 0; i < badTargets.length; i++) {
            require(!LeanXmss.isValidVerifier(badTargets[i]), "bad double passed isValidVerifier");
            try this.verifyInterfaceExternal(badTargets[i], validPk, validMsg, validSig) returns (bool) {
                revert("malformed test double did not revert on ABI decode");
            } catch {}
        }

        // Poison caller free memory past the free memory pointer before ABI-encoding calls.
        assembly {
            let fmp := mload(0x40)
            for { let off := 0 } lt(off, 4096) { off := add(off, 32) } {
                mstore(add(fmp, off), not(0))
            }
        }
        require(verifier.verify(validPk, validMsg, validSig), "dirty caller memory broke verify");
        require(!verifier.verify(validPk, validMsg, new bytes(2263)), "dirty caller memory broke short sig");
    }
}
