// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {ILeanXmss} from "../src/ILeanXmss.sol";
import {LeanXmss} from "../src/LeanXmss.sol";
import {ReplayRunner} from "./helpers/ReplayRunner.sol";
import {VmLib} from "./helpers/Vm.sol";

/// @notice Tests direct execution of committed `evm/bytecode/leanxmss_initcode.hex` (`ctor.eas`),
///         `CREATE` / `CREATE2` determinism, non-payable constructor enforcement, `LeanXmss`
///         codehash helpers, malformed test doubles, and caller memory hygiene.
contract LeanXmssDeployerTest is ReplayRunner {
    bytes internal validPk;
    bytes internal validMsg;
    bytes internal validSig;

    function setUp() public {
        initControls();
        ReplayRecord[] memory recs = loadReplayBatch("../vectors/verify/corpus.bin");
        for (uint256 i = 0; i < recs.length; i++) {
            if (recs[i].expectedOutcome == OUTCOME_TRUE) {
                bytes memory cd = recs[i].calldataBytes;
                bytes memory body = new bytes(cd.length - 4);
                assembly {
                    mcopy(add(body, 32), add(cd, 36), sub(mload(cd), 4))
                }
                (validPk, validMsg, validSig) = abi.decode(body, (bytes, bytes, bytes));
                break;
            }
        }
        require(validPk.length == 40 && validMsg.length == 40 && validSig.length == 2264, "missing valid fixture");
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

    function test_initcodeMatchesCommittedBytecodeAndNonPayableConstructor() public {
        bytes memory committedRuntime = VmLib.vm.parseBytes(VmLib.vm.readFile("bytecode/leanxmss.hex"));
        bytes memory committedInit = VmLib.vm.parseBytes(VmLib.vm.readFile("bytecode/leanxmss_initcode.hex"));

        require(committedRuntime.length == 908, "unexpected runtime length");
        require(committedInit.length == 926, "unexpected initcode length");
        require(keccak256(committedRuntime) == LeanXmss.RUNTIME_CODEHASH, "RUNTIME_CODEHASH mismatch");

        // Direct CREATE of committed initcode deploys verbatim runtime.
        address direct = deployRaw(committedInit);
        require(keccak256(direct.code) == keccak256(committedRuntime), "direct CREATE runtime mismatch");
        require(LeanXmss.isValidVerifier(direct), "direct CREATE failed isValidVerifier");
        require(ILeanXmss(direct).verify(validPk, validMsg, validSig), "direct CREATE verifier rejected valid sig");

        // Funded CREATE with ETH must revert (ctor.eas is non-payable), while a payable control succeeds.
        VmLib.vm.deal(address(this), 5 ether);
        bytes memory payableInit = hex"6001600a5f3960015ff300";
        address payableCtrl;
        assembly {
            payableCtrl := create(1, add(payableInit, 32), mload(payableInit))
        }
        require(payableCtrl != address(0) && payableCtrl.balance == 1, "payable ctor control failed");

        uint256[2] memory values = [uint256(1), 1 ether];
        for (uint256 i = 0; i < values.length; i++) {
            uint256 val = values[i];
            address funded;
            assembly {
                funded := create(val, add(committedInit, 32), mload(committedInit))
            }
            require(funded == address(0), "non-payable ctor accepted ETH endowment");
        }
    }

    function test_create2AddressPredictionAndDuplicateSalt() public {
        bytes memory committedInit = VmLib.vm.parseBytes(VmLib.vm.readFile("bytecode/leanxmss_initcode.hex"));
        bytes32 salt = keccak256("leanXMSS-create2-deployer-test");
        address predicted = address(
            uint160(uint256(keccak256(abi.encodePacked(bytes1(0xff), address(this), salt, keccak256(committedInit)))))
        );

        address deployed;
        assembly {
            deployed := create2(0, add(committedInit, 32), mload(committedInit), salt)
        }
        require(deployed == predicted, "CREATE2 predicted address mismatch");
        require(LeanXmss.isValidVerifier(deployed), "CREATE2 deployed wrong codehash");
        require(ILeanXmss(deployed).verify(validPk, validMsg, validSig), "CREATE2 verifier rejected valid sig");

        // Duplicate salt must fail cleanly (return address(0)).
        address duplicate;
        assembly {
            duplicate := create2(0, add(committedInit, 32), mload(committedInit), salt)
        }
        require(duplicate == address(0), "duplicate CREATE2 salt unexpectedly succeeded");
    }

    function test_codehashHelpersAndMalformedTestDoubles() public {
        ILeanXmss verifier = deployVerifier();

        // Constants and valid address checks.
        require(LeanXmss.PUBLIC_KEY_BYTES == 40, "PUBLIC_KEY_BYTES");
        require(LeanXmss.MESSAGE_BYTES == 40, "MESSAGE_BYTES");
        require(LeanXmss.SIGNATURE_BYTES == 2264, "SIGNATURE_BYTES");
        require(LeanXmss.isValidVerifier(address(verifier)), "valid verifier reported invalid");
        require(!LeanXmss.isValidVerifier(address(this)), "wrong contract reported valid");
        require(!LeanXmss.isValidVerifier(address(0)), "zero address reported valid");
        require(address(this.requireValidExternal(address(verifier))) == address(verifier), "requireValid failed");

        // requireValidVerifier reverts with exact InvalidVerifierCodehash(addr, actual, expected) payload.
        address wrong = address(this);
        try this.requireValidExternal(wrong) {
            revert("requireValidVerifier accepted wrong contract");
        } catch (bytes memory err) {
            bytes memory expectedErr = abi.encodeWithSelector(
                LeanXmss.InvalidVerifierCodehash.selector, wrong, wrong.codehash, LeanXmss.RUNTIME_CODEHASH
            );
            require(keccak256(err) == keccak256(expectedErr), "InvalidVerifierCodehash payload mismatch");
        }

        // Malformed test doubles: empty EOA, 31-byte short return, and non-boolean word `2` all revert
        // under standard Solidity ABI decoding on `ILeanXmss.verify`.
        address emptyEoa = address(0x000000000000000000000000000000000000dEaD);
        // Runtime: PUSH1 0x1f PUSH0 RETURN (31 zero bytes)
        address shortRet = deployRaw(hex"6004600a5f3960045ff3601f5ff3");
        // Runtime: PUSH1 2 PUSH0 MSTORE PUSH1 32 PUSH0 RETURN (non-bool 2)
        address nonBool = deployRaw(hex"6008600a5f3960085ff360025f5260205ff3");

        address[3] memory badTargets = [emptyEoa, shortRet, nonBool];
        for (uint256 i = 0; i < badTargets.length; i++) {
            require(!LeanXmss.isValidVerifier(badTargets[i]), "bad double passed isValidVerifier");
            try this.verifyInterfaceExternal(badTargets[i], validPk, validMsg, validSig) returns (bool) {
                revert("malformed test double did not revert on ABI decode");
            } catch {}
        }
    }

    function test_dirtyCallerMemoryEncodingHygiene() public {
        ILeanXmss verifier = deployVerifier();

        // Poison caller free memory past the free memory pointer with 0xff bytes before calling.
        assembly {
            let fmp := mload(0x40)
            for { let off := 0 } lt(off, 4096) { off := add(off, 32) } {
                mstore(add(fmp, off), not(0))
            }
        }
        require(verifier.verify(validPk, validMsg, validSig), "dirty caller memory broke verify");

        bytes memory shortSig = new bytes(2263);
        require(!verifier.verify(validPk, validMsg, shortSig), "dirty caller memory broke short sig");
    }
}
