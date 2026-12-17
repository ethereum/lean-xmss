// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {CallRecorder} from "./CallRecorder.sol";
import {VmLib} from "./Vm.sol";

/// @notice Shared parser and replay runner for `LXRV` v1 length-framed binary batches.
/// @dev Format matches `scripts/replay_encode.py`:
///      Header: "LXRV" (4) | version=1 (4) | count (4)
///      Record: id_len (2) | id | outcome (1) | flags (1) | expected_gas (4) | callvalue (8) | cd_len (4) | calldata
abstract contract ReplayRunner is CallRecorder {
    uint8 internal constant FLAG_VALID_TYPED = 0x01;
    uint8 internal constant FLAG_EARLY_EXIT = 0x02;
    uint8 internal constant FLAG_FULL_PATH = 0x04;
    uint8 internal constant FLAG_USE_CALL_VALUE = 0x08;

    struct ReplayRecord {
        string id;
        uint8 expectedOutcome;
        uint8 flags;
        uint32 expectedGas;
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

    function _decodeRecord(bytes memory data, uint256 pos)
        internal
        pure
        returns (ReplayRecord memory rec, bytes32 idHash, uint256 nextPos)
    {
        uint16 idLen = _readU16(data, pos);
        pos += 2;
        require(idLen > 0, "ReplayRunner: empty case id");
        bytes memory idBytes = _slice(data, pos, idLen);
        pos += idLen;
        idHash = keccak256(idBytes);

        require(pos + 18 <= data.length, "ReplayRunner: truncated record header");
        rec.id = string(idBytes);
        rec.expectedOutcome = uint8(data[pos]);
        rec.flags = uint8(data[pos + 1]);
        rec.expectedGas = _readU32(data, pos + 2);
        rec.callvalue = _readU64(data, pos + 6);
        uint32 cdLen = _readU32(data, pos + 14);
        pos += 18;

        rec.calldataBytes = _slice(data, pos, cdLen);
        nextPos = pos + cdLen;
    }

    function loadReplayBatch(string memory path) internal view returns (ReplayRecord[] memory recs) {
        bytes memory data = VmLib.vm.readFileBinary(path);
        require(data.length >= 12, "ReplayRunner: file too short for header");
        require(_readU32(data, 0) == 0x4c585256, "ReplayRunner: bad LXRV magic");
        require(_readU32(data, 4) == 1, "ReplayRunner: unsupported LXRV version");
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
}
