"""Run the repository's signer and verifier and the deployed EVM runtime."""

import hashlib
import os
import sys
import traceback
from pathlib import Path
from unittest.mock import patch

from ethereum.crypto.hash import keccak256
from ethereum.forks.prague.state import State, TransientStorage
from ethereum.forks.prague.vm import BlockEnvironment, Message, TransactionEnvironment
from ethereum.forks.prague.vm.exceptions import Revert
from ethereum.forks.prague.vm.instructions import keccak
from ethereum.forks.prague.vm.interpreter import process_message
from ethereum_types.bytes import Bytes20, Bytes32
from ethereum_types.numeric import U64, U256, Uint

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "scripts"), str(ROOT / "evm")]
import gen_vectors
import verifier_replay
import replay_encode
import xmss

CODE, _, _ = replay_encode.load_verified_runtime()
CALLER = Bytes20(bytes(20))
TARGET = Bytes20(bytes.fromhex("c0de" * 10))
GAS = Uint(100_000)


VECTORS = replay_encode.load_jsonl_cases(
    [ROOT / "vectors" / "verify"], strict_suites=True)


def execute(data):
    block = BlockEnvironment(
        chain_id=U64(1), state=State(), block_gas_limit=GAS, block_hashes=[],
        coinbase=CALLER, number=Uint(1), base_fee_per_gas=Uint(0),
        time=U256(1), prev_randao=Bytes32(bytes(32)), excess_blob_gas=U64(0),
        parent_beacon_block_root=Bytes32(bytes(32)))
    tx = TransactionEnvironment(
        origin=CALLER, gas_price=Uint(0), gas=GAS, access_list_addresses=set(),
        access_list_storage_keys=set(), transient_storage=TransientStorage(),
        blob_versioned_hashes=(), authorizations=(), index_in_block=None,
        tx_hash=None)
    message = Message(
        block_env=block, tx_env=tx, caller=CALLER, target=TARGET,
        current_target=TARGET, code_address=TARGET, code=CODE, gas=GAS,
        value=U256(0), data=data, depth=Uint(0), should_transfer_value=False,
        is_static=True, accessed_addresses={CALLER, TARGET},
        accessed_storage_keys=set(), disable_precompiles=False, parent_evm=None)
    inputs = []

    def record(data):
        inputs.append(data.hex())
        return keccak256(data)

    with patch.object(keccak, "keccak256", record):
        result = process_message(message)
    if isinstance(result.error, Revert):
        # The verifier reverts with no data. Any other halt is an error.
        if result.output:
            raise ValueError("revert carried data")
        return "revert", inputs
    if result.error is not None:
        raise result.error
    return result.output.hex(), inputs


def sign(index, message):
    # Derive a reproducible test seed for just this leaf and message.
    seed = hashlib.sha256(index.to_bytes(4, "big") + message).digest()
    with patch.object(xmss, "keccak256", keccak256):
        pk, sk = xmss.keygen_range(seed, index, index)
        sig = xmss.sign(sk, index, message)
    return pk.hex(), sig.hex()


def fields(row):
    failures = row["fails"]
    if "size" in failures:
        depth = "size"
    elif "codeword" in failures:
        depth = "digest"
    else:
        depth = "root"
    return [row["id"], str(row["expected"]).lower(), depth,
            row["public_key"], row["message"], row["signature"]]


def answer(line):
    match line.split():
        case ["count"]:
            return [len(VECTORS)]
        case ["vector", index]:
            return fields(VECTORS[int(index)])
        case ["batch", seed, leaf, message, param, *choices]:
            cases = verifier_replay.build_cases(
                bytes.fromhex(seed), int(leaf), bytes.fromhex(message),
                bytes.fromhex(param), *map(int, choices))
        case ["windows", seed]:
            cases = verifier_replay.build_window_cases(int(seed, 16))
        case ["sign", index, message]:
            return sign(int(index), bytes.fromhex(message))
        case ["verify", key, message, signature]:
            args = tuple(map(replay_encode.unhex, (key, message, signature)))
            verdict = xmss.verify(*args)
            output, inputs = execute(replay_encode.encode_calldata(*args))
            return [str(verdict).lower(), output, *inputs]
        case _:
            raise ValueError("unknown verifier test request")
    verifier_replay.replay(cases, line.strip(), os.getenv("LEANXMSS_ARTIFACTS"))
    return [field for row in cases for field in fields(row)]


if __name__ == "__main__":
    gen_vectors.enable_fast_hashes()
    for line in sys.stdin:
        try:
            print(*answer(line), flush=True)
        except (OSError, verifier_replay.ToolError):
            raise
        except Exception as error:
            traceback.print_exc()
            print("error", type(error).__name__, flush=True)
