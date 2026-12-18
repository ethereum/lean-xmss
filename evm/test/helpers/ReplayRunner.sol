// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {CallRecorder} from "./CallRecorder.sol";
import {VmLib} from "./Vm.sol";

/// @notice Shared parser and replay runner for `LXRV` v2 length-framed binary batches.
/// @dev Format matches `scripts/replay_encode.py`:
///      Header: "LXRV" (4) | version=2 (4) | count (4)
///      Record: id_len (2) | id | outcome (1) | path_class (1) | callvalue (8) | cd_len (4) | calldata
abstract contract ReplayRunner is CallRecorder {
    uint8 internal constant PATH_ANY = 0;
    uint8 internal constant PATH_EARLY_EXIT = 1;
    uint8 internal constant PATH_FULL_PATH = 2;

    struct ReplayRecord {
        string id;
        uint8 expectedOutcome;
        uint8 pathClass;
        uint64 callvalue;
        bytes calldataBytes;
    }

    function _readU16(bytes memory data, uint256 pos) internal pure returns (uint16 v) {
        require(pos + 2 <= data.length, "ReplayRunner: truncated u16");
        assembly {
            v := shr(240, mload(add(add(data, 32), pos)))
        }
    }

    function _readU32(bytes memory data, uint256 pos) internal pure returns (uint32 v) {
        require(pos + 4 <= data.length, "ReplayRunner: truncated u32");
        assembly {
            v := shr(224, mload(add(add(data, 32), pos)))
        }
    }

    function _readU64(bytes memory data, uint256 pos) internal pure returns (uint64 v) {
        require(pos + 8 <= data.length, "ReplayRunner: truncated u64");
        assembly {
            v := shr(192, mload(add(add(data, 32), pos)))
        }
    }

    function _slice(bytes memory data, uint256 pos, uint256 len) internal pure returns (bytes memory out) {
        require(pos + len <= data.length, "ReplayRunner: truncated slice");
        out = new bytes(len);
        assembly {
            mcopy(add(out, 32), add(add(data, 32), pos), len)
        }
    }

    function _readId(bytes memory data, uint256 pos)
        internal
        pure
        returns (string memory id, bytes32 idHash, uint256 nextPos)
    {
        uint16 idLen = _readU16(data, pos);
        require(idLen > 0, "ReplayRunner: empty id");
        bytes memory idBytes = _slice(data, pos + 2, idLen);
        return (string(idBytes), keccak256(idBytes), pos + 2 + idLen);
    }

    function _readBlob(bytes memory data, uint256 pos) internal pure returns (bytes memory blob, uint256 nextPos) {
        uint32 blobLen = _readU32(data, pos);
        return (_slice(data, pos + 4, blobLen), pos + 4 + blobLen);
    }

    function _decodeRecord(bytes memory data, uint256 pos)
        internal
        pure
        returns (ReplayRecord memory rec, bytes32 idHash, uint256 nextPos)
    {
        (rec.id, idHash, pos) = _readId(data, pos);
        require(pos + 10 <= data.length, "ReplayRunner: truncated record header");
        rec.expectedOutcome = uint8(data[pos]);
        rec.pathClass = uint8(data[pos + 1]);
        require(rec.pathClass <= PATH_FULL_PATH, "ReplayRunner: invalid path class");
        rec.callvalue = _readU64(data, pos + 2);
        (rec.calldataBytes, nextPos) = _readBlob(data, pos + 10);
    }

    function loadReplayBatch(string memory path) internal view returns (ReplayRecord[] memory recs) {
        bytes memory data = VmLib.vm.readFileBinary(path);
        require(data.length >= 12, "ReplayRunner: file too short for header");
        require(_readU32(data, 0) == 0x4c585256, "ReplayRunner: bad LXRV magic");
        require(_readU32(data, 4) == 2, "ReplayRunner: unsupported LXRV version");
        uint32 count = _readU32(data, 8);
        require(count > 0, "ReplayRunner: empty batch");

        recs = new ReplayRecord[](count);
        bytes32[] memory seenIds = new bytes32[](count);
        uint256 pos = 12;

        for (uint256 i = 0; i < count; i++) {
            bytes32 idHash;
            (recs[i], idHash, pos) = _decodeRecord(data, pos);
            for (uint256 j = 0; j < i; j++) {
                require(seenIds[j] != idHash, "ReplayRunner: duplicate case id");
            }
            seenIds[i] = idHash;
        }
        require(pos == data.length, "ReplayRunner: trailing bytes past EOF");
    }

    function decodeVerifyArgs(bytes memory cd)
        internal
        pure
        returns (bytes memory pk, bytes memory message, bytes memory sig)
    {
        require(cd.length >= 0x64, "ReplayRunner: calldata too short for ABI decode");
        (pk, message, sig) = abi.decode(_slice(cd, 4, cd.length - 4), (bytes, bytes, bytes));
    }

    function findRecord(ReplayRecord[] memory recs, string memory id) internal pure returns (bytes memory) {
        bytes32 want = keccak256(bytes(id));
        for (uint256 i = 0; i < recs.length; i++) {
            if (keccak256(bytes(recs[i].id)) == want) return recs[i].calldataBytes;
        }
        revert(string.concat("ReplayRunner: missing fixture ", id));
    }

    function findFirstByPath(ReplayRecord[] memory recs, uint8 outcome, uint8 pathClass)
        internal
        pure
        returns (bytes memory)
    {
        for (uint256 i = 0; i < recs.length; i++) {
            if (recs[i].expectedOutcome == outcome && recs[i].pathClass == pathClass) {
                return recs[i].calldataBytes;
            }
        }
        revert("ReplayRunner: missing path fixture");
    }

    function checkReplayRecord(address target, ReplayRecord memory r) internal view returns (CallObs memory obs) {
        obs = observeStatic(target, r.calldataBytes);
        require(
            obs.outcome == r.expectedOutcome,
            string.concat(
                "outcome mismatch case=",
                r.id,
                " got=",
                VmLib.vm.toString(obs.outcome),
                " want=",
                VmLib.vm.toString(r.expectedOutcome)
            )
        );
        require(
            obs.warmGas <= WORST_CASE_WARM_GAS,
            string.concat("warm gas bound exceeded case=", r.id, " got=", VmLib.vm.toString(obs.warmGas))
        );
        if (r.pathClass == PATH_EARLY_EXIT) {
            require(
                obs.warmGas < 2_000,
                string.concat("expected early exit case=", r.id, " got=", VmLib.vm.toString(obs.warmGas))
            );
        } else if (r.pathClass == PATH_FULL_PATH) {
            require(
                obs.warmGas > 15_000,
                string.concat("expected full path case=", r.id, " got=", VmLib.vm.toString(obs.warmGas))
            );
        }
    }
}
