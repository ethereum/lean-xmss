#!/usr/bin/env python3
"""Targeted semantic bytecode mutation controls for the 908-byte leanXMSS EVM verifier.

    python3 evm/scripts/semantic_mutants.py

Pins `evm/bytecode/leanxmss.hex` by its raw binary SHA-256 and `evm/src/LeanXmss.sol`
`RUNTIME_CODEHASH`, validates instruction boundaries & stack-arity preservation for every
mutant, verifies the unmodified baseline runtime first through the shared `ReplayRunner` +
`CallRecorder` Foundry harness (`evm/test/SemanticMutantsReplay.t.sol`), then evaluates
semantic mutations across every logical stage of `evm/asm/main.eas`:
  - Entry & fast-path ABI decoder / wire guards
  - Cold-path `@slow_validate` dynamic-ABI bounds & length guards
  - Message digest & codeword digit-sum reducer
  - WOTS+C chains, 4-lane dispatch, digest-byte selection & leaf compression
  - Merkle climb, sibling copy length, final 20-byte root comparison & canonical return width

Every mutant carries an explicit sentinel obligation `(case_prefix, allowed_got_outcomes, want_outcome)`.
Reports semantic kills, sentinel mismatches, halt/OOG kills, gas-only diffs (never counted as kills),
survivors, and runner errors separately, gating on 100% obligation-matched semantic kills.
"""

import hashlib
import os
import re
import struct
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
EVM_DIR = os.path.dirname(HERE)
ROOT = os.path.dirname(EVM_DIR)
sys.path[:0] = [os.path.join(ROOT, "scripts"), EVM_DIR]

import replay_encode  # noqa: E402

# Raw binary SHA-256 and length of evm/bytecode/leanxmss.hex.
PINNED_RUNTIME_SHA256 = "82fc233ceb6da9c110e8ca99eb4f678e29282aeac05d02bc92e4600d020abcff"
PINNED_RUNTIME_LEN = 908

MUTANTS_MAGIC = b"LXMT"
MUTANTS_VERSION = 1

O_TRUE = replay_encode.OUTCOME_TRUE        # 1
O_FALSE = replay_encode.OUTCOME_FALSE      # 2
O_REV = replay_encode.OUTCOME_REVERT_EMPTY # 3
O_OTHER = 5                                # malformed return/revert width

# Exact stack (pops, pushes) for opcode-replacement controls.
OPCODE_ARITY = {
    0x10: (2, 1),  # LT
    0x11: (2, 1),  # GT
    0x14: (2, 1),  # EQ
    0x16: (2, 1),  # AND
    0x17: (2, 1),  # OR
    0x18: (2, 1),  # XOR
    0x1C: (2, 1),  # SHR
    0x34: (0, 1),  # CALLVALUE
    0x5F: (0, 1),  # PUSH0
}

# (id, stage, pc, orig_hex, mut_hex, case_prefix, allowed_got, want_outcome, description, is_jumpdest_retarget)
SEMANTIC_MUTANTS = [
    # --- Stage A: Entry & fast-path ABI decoder / wire guards ---
    ("abi_skip_callvalue", "abi", 0x000, "34", "5f", "wire/nonzero_callvalue", (O_TRUE,), O_REV,
     "CALLVALUE -> PUSH0 (accepts nonzero ETH)", False),
    ("abi_tighten_head_min", "abi", 0x007, "64", "65", "wire/head_100_zero_offsets", (O_REV,), O_FALSE,
     "head min calldatasize 0x64 -> 0x65 (rejects valid 100B zero-offset call)", False),
    ("abi_selector_bit", "abi", 0x016, "a1", "a0", "valid/", (O_REV,), O_TRUE,
     "flip bit 0 of verify(bytes,bytes,bytes) selector", False),
    ("abi_weaken_cds_fast_min", "abi", 0x01D, "0a1c", "0a1b", "wire/body_2587", (O_FALSE, O_TRUE), O_REV,
     "fast-path cds min 0x0a1c -> 0x0a1b (accepts 2587B truncated sig)", False),
    ("abi_wrong_pk_off", "abi", 0x029, "60", "61", "valid/", (O_REV,), O_TRUE,
     "canonical pk offset 0x60 -> 0x61", False),
    ("abi_wrong_msg_off", "abi", 0x02F, "c0", "c1", "valid/", (O_REV,), O_TRUE,
     "canonical msg offset 0xc0 -> 0xc1", False),
    ("abi_fast_or_to_xor_msg_off", "abi", 0x031, "17", "18", "wire/pair_bad_pk_msg_off", (O_TRUE,), O_REV,
     "fast-path pk_off|msg_off guard OR -> XOR", False),
    ("abi_wrong_sig_off", "abi", 0x036, "0120", "0121", "valid/", (O_REV,), O_TRUE,
     "canonical sig offset 0x120 -> 0x121", False),
    ("abi_fast_or_to_xor_sig_off", "abi", 0x039, "17", "18", "wire/pair_bad_msg_sig_off", (O_TRUE,), O_REV,
     "fast-path msg_off|sig_off guard OR -> XOR", False),
    ("abi_fast_pk_len", "abi", 0x03E, "28", "29", "valid/", (O_REV,), O_TRUE,
     "fast-path pk_len 40 -> 41", False),
    ("abi_fast_or_to_xor_pk_len", "abi", 0x040, "17", "18", "wire/pair_bad_sig_off_pk_len", (O_TRUE,), O_REV,
     "fast-path sig_off|pk_len guard OR -> XOR", False),
    ("abi_fast_msg_len", "abi", 0x045, "28", "29", "valid/", (O_REV,), O_TRUE,
     "fast-path msg_len 40 -> 41", False),
    ("abi_fast_or_to_xor_msg_len", "abi", 0x047, "17", "18", "wire/pair_bad_pk_msg_len", (O_TRUE,), O_FALSE,
     "fast-path pk_len|msg_len guard OR -> XOR", False),
    ("abi_fast_sig_len", "abi", 0x04D, "08d8", "08d9", "valid/", (O_REV,), O_TRUE,
     "fast-path sig_len 2264 -> 2265", False),
    ("abi_fast_or_to_xor_sig_len", "abi", 0x050, "17", "18", "wire/pair_bad_msg_sig_len", (O_TRUE,), O_FALSE,
     "fast-path msg_len|sig_len guard OR -> XOR", False),
    ("abi_drop_pk_pad", "abi", 0x055, "40", "48", "wire/dirty_pk_pad_last", (O_TRUE,), O_REV,
     "pk padding shr 64 -> 72 (misses last padding byte 0xc3)", False),
    ("abi_fast_or_to_xor_pk_pad", "abi", 0x057, "17", "18", "wire/pair_sig_len_pk_pad", (O_TRUE,), O_FALSE,
     "fast-path sig_len|pk_pad guard OR -> XOR", False),
    ("abi_drop_msg_pad", "abi", 0x05D, "40", "48", "wire/dirty_msg_pad_last", (O_TRUE,), O_REV,
     "msg padding shr 64 -> 72 (misses last padding byte 0x123)", False),
    ("abi_fast_or_to_xor_msg_pad", "abi", 0x05F, "17", "18", "wire/pair_pk_msg_pad", (O_TRUE,), O_REV,
     "fast-path pk_pad|msg_pad guard OR -> XOR", False),
    ("abi_drop_sig_pad", "abi", 0x065, "c0", "c8", "wire/dirty_sig_pad_last", (O_TRUE,), O_REV,
     "sig padding shr 192 -> 200 (misses last padding byte 0xa23)", False),
    ("abi_fast_or_to_xor_sig_pad", "abi", 0x067, "17", "18", "wire/pair_msg_sig_pad", (O_TRUE,), O_REV,
     "fast-path msg_pad|sig_pad guard OR -> XOR", False),

    # --- Stage B: Cold-path @slow_validate dynamic-ABI guards ---
    ("slow_pk_off_gt_to_eq", "slow", 0x31A, "11", "14", "wire/slow_pk_off_oob", (O_FALSE,), O_REV,
     "slow_validate pk_off > max_off GT -> EQ (accepts OOB pk_off)", False),
    ("slow_pk_len_gt_to_eq", "slow", 0x32B, "11", "14", "wire/slow_pk_len_oob", (O_FALSE,), O_REV,
     "slow_validate pk_len > avail GT -> EQ (accepts OOB pk_len)", False),
    ("slow_pk_len_40_to_41", "slow", 0x331, "28", "29", "wire/dirty_pk_pad_last", (O_FALSE,), O_REV,
     "slow_validate pk_len == 40 -> 41 (turns dirty pad revert into false)", False),
    ("slow_msg_off_gt_to_eq", "slow", 0x33B, "11", "14", "wire/slow_msg_off_oob", (O_FALSE,), O_REV,
     "slow_validate msg_off > max_off GT -> EQ (accepts OOB msg_off)", False),
    ("slow_msg_len_gt_to_eq", "slow", 0x34C, "11", "14", "wire/slow_msg_len_oob", (O_FALSE,), O_REV,
     "slow_validate msg_len > avail GT -> EQ (accepts OOB msg_len)", False),
    ("slow_msg_len_40_to_41", "slow", 0x352, "28", "29", "wire/dirty_pk_pad_last", (O_FALSE,), O_REV,
     "slow_validate msg_len == 40 -> 41 (turns dirty pad revert into false)", False),
    ("slow_or_to_xor_pk_msg", "slow", 0x354, "17", "18", "wire/pair_bad_pk_msg_len", (O_REV,), O_FALSE,
     "slow_validate pk_bad|msg_bad OR -> XOR (turns wrong lengths into revert)", False),
    ("slow_sig_off_gt_to_eq", "slow", 0x35D, "11", "14", "wire/slow_sig_off_oob", (O_FALSE,), O_REV,
     "slow_validate sig_off > max_off GT -> EQ (accepts OOB sig_off)", False),
    ("slow_sig_len_gt_to_eq", "slow", 0x36E, "11", "14", "wire/slow_sig_len_oob", (O_FALSE,), O_REV,
     "slow_validate sig_len > avail GT -> EQ (accepts OOB sig_len)", False),
    ("slow_sig_len_2264_to_2265", "slow", 0x374, "08d8", "08d9", "wire/dirty_pk_pad_last", (O_FALSE,), O_REV,
     "slow_validate sig_len == 2264 -> 2265 (turns dirty pad revert into false)", False),
    ("slow_or_to_xor_sig", "slow", 0x377, "17", "18", "wire/pair_bad_msg_sig_len", (O_REV,), O_FALSE,
     "slow_validate bad1|sig_bad OR -> XOR (turns wrong lengths into revert)", False),

    # --- Stage C: Message digest & codeword digit-sum reducer ---
    ("digest_e_shr_224", "digest", 0x071, "e0", "d8", "valid/", (O_FALSE,), O_TRUE,
     "leaf index e extraction shr 224 -> 216", False),
    ("digest_p_clean_shr", "digest", 0x081, "60", "58", "valid/", (O_FALSE,), O_TRUE,
     "P low-12-byte cleanup shr 96 -> 88 (leaks root byte into ADRS word 0)", False),
    ("digest_frame_const", "digest", 0x093, "4d", "4c", "valid/", (O_FALSE,), O_TRUE,
     "corrupt FRAME_WORD domain separator byte", False),
    ("digest_m1_e_shift", "digest", 0x0BB, "a0", "98", "valid/", (O_FALSE,), O_TRUE,
     "e << 160 -> e << 152 in message digest", False),
    ("digest_len_0x7c", "digest", 0x0C3, "7c", "7b", "valid/", (O_FALSE,), O_TRUE,
     "digest keccak len 0x7c -> 0x7b", False),
    ("digit_shr_96_to_88", "digit", 0x0C8, "60", "58", "valid/", (O_FALSE,), O_TRUE,
     "digit reducer shr 96 -> 88 (leaks low tail byte)", False),
    ("digit_shr_96_to_104", "digit", 0x0C8, "60", "68", "valid/", (O_FALSE,), O_TRUE,
     "digit reducer shr 96 -> 104 (drops last 4 digits)", False),
    ("digit_mask_2bit", "digit", 0x0D3, "33", "32", "valid/", (O_FALSE,), O_TRUE,
     "corrupt MASK_2BIT constant", False),
    ("digit_mask_4bit", "digit", 0x0F3, "0f", "0e", "valid/", (O_FALSE,), O_TRUE,
     "corrupt MASK_4BIT constant", False),
    ("digit_byte_ones", "digit", 0x108, "01", "00", "valid/", (O_FALSE,), O_TRUE,
     "drop one byte from MUL_SUM8 multiplier", False),
    ("digit_byte_idx", "digit", 0x11A, "0c", "0d", "valid/", (O_FALSE,), O_TRUE,
     "sum BYTE index 12 -> 13", False),
    ("codeword_target_sum_161", "digit", 0x11D, "a0", "a1", "valid/", (O_FALSE,), O_TRUE,
     "target_sum 160 -> 161", False),
    ("codeword_target_sum_128", "digit", 0x11D, "a0", "80", "valid/", (O_FALSE,), O_TRUE,
     "target_sum 160 -> 128", False),
    ("codeword_xor_to_lt", "digit", 0x11E, "18", "10", "codeword/", (O_TRUE,), O_FALSE,
     "codeword check XOR -> LT (accepts sum <= 160)", False),
    ("codeword_xor_to_gt", "digit", 0x11E, "18", "11", "codeword/", (O_TRUE,), O_FALSE,
     "codeword check XOR -> GT (accepts sum >= 160)", False),
    ("branch_retarget_codeword_to_revert", "digit", 0x120, "0380", "0388", "codeword/", (O_REV,), O_FALSE,
     "retarget codeword fail @return_false -> @do_revert", True),

    # --- Stage D: WOTS+C chains, 4-lane dispatch & leaf compression ---
    ("wots_e_hi_shift", "wots", 0x125, "10", "18", "valid/", (O_FALSE,), O_TRUE,
     "e >> 16 -> e >> 24 in chain/leaf header", False),
    ("wots_e_lo_shift", "wots", 0x12B, "f0", "e8", "valid/", (O_FALSE,), O_TRUE,
     "e << 240 -> e << 232 in chain/leaf header", False),
    ("wots_swap_buf_pos", "wots", 0x132, "02", "01", "valid/", (O_FALSE,), O_TRUE,
     "MEM_X chain step pos 2 -> 1", False),
    ("wots_leaf_type", "wots", 0x155, "01", "02", "valid/", (O_FALSE,), O_TRUE,
     "TYP_WOTS_PK leaf domain type 1 -> 2", False),
    ("wots_digest_byte_shift", "wots", 0x162, "02", "03", "valid/", (O_FALSE,), O_TRUE,
     "digest byte selection i >> 2 -> i >> 3 across 4-chain passes", False),
    ("wots_lane0_mask", "wots", 0x174, "40", "80", "valid/", (O_FALSE,), O_TRUE,
     "lane 0 threes mask 0x40 -> 0x80", False),
    ("wots_lane0_and_to_lt", "wots", 0x175, "16", "10", "valid/", (O_FALSE,), O_TRUE,
     "lane 0 threes guard AND -> LT", False),
    ("wots_lane0_mstore8_off", "wots", 0x1A9, "25", "24", "valid/", (O_FALSE,), O_TRUE,
     "lane 0 chain-index MSTORE8 offset 0x25 -> 0x24", False),
    ("wots_lane3_mask", "wots", 0x25B, "01", "02", "valid/", (O_FALSE,), O_TRUE,
     "lane 3 threes mask 0x01 -> 0x02", False),
    ("wots_loop_bound_76", "wots", 0x2AA, "50", "4c", "valid/", (O_FALSE,), O_TRUE,
     "WOTS chain loop bound 80 -> 76 (drops last 4 chains)", False),
    ("wots_leaf_size", "wots", 0x2B5, "6a", "56", "valid/", (O_FALSE,), O_TRUE,
     "leaf hash size 0x66a -> 0x656 (drops last chain)", False),

    # --- Stage E: Merkle climb, final 20-byte root comparison & return width ---
    ("merkle_tree_type", "merkle", 0x2BB, "02", "01", "valid/", (O_FALSE,), O_TRUE,
     "TYP_TREE domain type 2 -> 1", False),
    ("merkle_parent_shift", "merkle", 0x2CA, "b0", "a8", "valid/", (O_FALSE,), O_TRUE,
     "Merkle parent << 176 -> 168", False),
    ("merkle_level_shift", "merkle", 0x2CE, "d0", "c8", "valid/", (O_FALSE,), O_TRUE,
     "Merkle lvl << 208 -> 200", False),
    ("merkle_drop_lr_xor", "merkle", 0x2D9, "14", "00", "valid/", (O_FALSE,), O_TRUE,
     "drop left/right sibling offset 0x14 -> 0x00", False),
    ("merkle_sibling_copy_len", "merkle", 0x2EE, "14", "13", "valid/", (O_FALSE,), O_TRUE,
     "sibling CALLDATACOPY len 20 -> 19", False),
    ("merkle_loop_bound_32", "merkle", 0x2FB, "21", "20", "valid/", (O_FALSE,), O_TRUE,
     "Merkle loop bound 33 -> 32 (stops at level 31)", False),
    ("root_cd_offset", "merkle", 0x304, "98", "84", "valid/", (O_FALSE,), O_TRUE,
     "final root calldata offset CD_ROOT 0x98 -> 0x84 (compares against P)", False),
    ("root_shr_96_to_88", "merkle", 0x308, "60", "58", "valid/", (O_FALSE,), O_TRUE,
     "final root shr 96 -> 88 (compares 21B, leaks hash tail)", False),
    ("root_shr_96_to_104", "merkle", 0x308, "60", "68", "root/changed_byte_19_", (O_TRUE,), O_FALSE,
     "final root shr 96 -> 104 (compares only 19B)", False),
    ("return_bool_width", "merkle", 0x30E, "20", "1f", "valid/", (O_OTHER,), O_TRUE,
     "final RETURN width 32 -> 31 (malformed non-ABI Boolean)", False),
]


def check(cond, msg="semantic_mutants invariant failed"):
    if not cond:
        raise RuntimeError(msg)


def parse_instructions(runtime):
    """Decodes EVM bytecode into `(opcode_pcs, push_operand_spans, jumpdests)`."""
    opcode_pcs = {}
    push_spans = []
    jumpdests = set()
    i = 0
    while i < len(runtime):
        op = runtime[i]
        if 0x60 <= op <= 0x7F:
            imm_len = op - 0x5F
            check(i + 1 + imm_len <= len(runtime), f"truncated PUSH at 0x{i:03x}")
            opcode_pcs[i] = (op, 1 + imm_len)
            push_spans.append((i + 1, i + 1 + imm_len))
            i += 1 + imm_len
        else:
            opcode_pcs[i] = (op, 1)
            if op == 0x5B:
                jumpdests.add(i)
            i += 1
    return opcode_pcs, push_spans, jumpdests


def load_verified_runtime():
    runtime = bytes.fromhex(open(os.path.join(EVM_DIR, "bytecode", "leanxmss.hex")).read().strip())
    raw_sha = hashlib.sha256(runtime).hexdigest()
    check(len(runtime) == PINNED_RUNTIME_LEN,
          f"leanxmss.hex len {len(runtime)} != pinned {PINNED_RUNTIME_LEN}")
    check(raw_sha == PINNED_RUNTIME_SHA256,
          f"leanxmss.hex raw binary sha256 {raw_sha} != pinned {PINNED_RUNTIME_SHA256}")
    lib_src = open(os.path.join(EVM_DIR, "src", "LeanXmss.sol")).read()
    m = re.search(r"RUNTIME_CODEHASH\s*=\s*0x([0-9a-fA-F]{64})", lib_src)
    check(m is not None, "RUNTIME_CODEHASH not found in evm/src/LeanXmss.sol")
    codehash = replay_encode._keccak256(runtime).hex()
    check(codehash == m.group(1).lower(),
          f"leanxmss.hex keccak256 {codehash} != LeanXmss.sol RUNTIME_CODEHASH {m.group(1)}")
    return runtime


def build_mutants(runtime):
    """Returns `[("__baseline__", runtime), (mutant_id, mutated_bytes), ...]` after strict checks."""
    opcode_pcs, push_spans, jumpdests = parse_instructions(runtime)
    out = [("__baseline__", runtime)]
    seen = set()
    for mid, _stage, pc, orig_hex, mut_hex, _pfx, _got, _want, _desc, is_retarget in SEMANTIC_MUTANTS:
        check(mid not in seen, f"duplicate mutant id: {mid}")
        seen.add(mid)
        orig = bytes.fromhex(orig_hex)
        mut = bytes.fromhex(mut_hex)
        check(len(orig) == len(mut) and len(orig) > 0, f"{mid}: length mismatch")
        check(orig != mut, f"{mid}: no-op mutation")
        check(pc + len(orig) <= len(runtime), f"{mid}: pc 0x{pc:x} out of range")
        actual = runtime[pc:pc + len(orig)]
        check(actual == orig, f"{mid}: at 0x{pc:03x} expected {orig_hex}, found {actual.hex()}")

        # Validate instruction-boundary alignment & stack-arity preservation.
        in_push_imm = any(lo <= pc and pc + len(orig) <= hi for lo, hi in push_spans)
        if in_push_imm:
            if is_retarget:
                dest = int.from_bytes(mut, "big")
                check(dest in jumpdests, f"{mid}: retarget 0x{dest:04x} is not a legal JUMPDEST")
        else:
            check(len(orig) == 1 and pc in opcode_pcs and opcode_pcs[pc][1] == 1,
                  f"{mid}: PC 0x{pc:03x} is neither inside a PUSH immediate nor a 1-byte opcode")
            orig_op, mut_op = orig[0], mut[0]
            check(orig_op in OPCODE_ARITY and mut_op in OPCODE_ARITY,
                  f"{mid}: opcode 0x{orig_op:02x}->0x{mut_op:02x} missing from OPCODE_ARITY")
            check(OPCODE_ARITY[orig_op] == OPCODE_ARITY[mut_op],
                  f"{mid}: stack arity mismatch {OPCODE_ARITY[orig_op]} vs {OPCODE_ARITY[mut_op]}")

        patched = bytearray(runtime)
        patched[pc:pc + len(mut)] = mut
        out.append((mid, bytes(patched)))
    return out


def pack_mutants(mutants):
    body = bytearray()
    for mid, code in mutants:
        id_b = mid.encode("utf-8")
        body.extend(struct.pack(">H", len(id_b)) + id_b + struct.pack(">I", len(code)) + code)
    return MUTANTS_MAGIC + struct.pack(">HI", MUTANTS_VERSION, len(mutants)) + bytes(body)


def _patch_word(cd, word_byte_off, fn):
    ba = bytearray(cd)
    val = int.from_bytes(ba[word_byte_off:word_byte_off + 32], "big")
    ba[word_byte_off:word_byte_off + 32] = fn(val).to_bytes(32, "big")
    return bytes(ba)


def _patch_byte(cd, byte_off, val):
    ba = bytearray(cd)
    ba[byte_off] = val
    return bytes(ba)


def build_wire_sentinels(valid_cd):
    """Builds targeted wire/ABI sentinel records covering every fast-path and @slow_validate guard."""
    F_VAL = replay_encode.FLAG_USE_CALL_VALUE
    recs = []
    recs.append(("wire/nonzero_callvalue_1wei", O_REV, F_VAL, 0, 1, valid_cd))
    # 100-byte valid ABI call: selector + (0, 0, 0) offsets -> all 3 lengths are 0 -> false.
    recs.append(("wire/head_100_zero_offsets", O_FALSE, 0, 0, 0, valid_cd[:4] + b"\x00" * 96))
    recs.append(("wire/head_99", O_REV, 0, 0, 0, valid_cd[:99]))
    bad_sel = bytearray(valid_cd)
    bad_sel[3] ^= 1
    recs.append(("wire/wrong_selector_bit0", O_REV, 0, 0, 0, bytes(bad_sel)))
    recs.append(("wire/body_2587", O_REV, 0, 0, 0, valid_cd[:2587]))

    # Fast-path padding single-byte sentinels (last byte of each padding range).
    recs.append(("wire/dirty_pk_pad_last", O_REV, 0, 0, 0, _patch_byte(valid_cd, 0xC3, 1)))
    recs.append(("wire/dirty_msg_pad_last", O_REV, 0, 0, 0, _patch_byte(valid_cd, 0x123, 1)))
    recs.append(("wire/dirty_sig_pad_last", O_REV, 0, 0, 0, _patch_byte(valid_cd, 0xA23, 1)))

    # Cold-path @slow_validate out-of-bounds offset and length sentinels.
    recs.append(("wire/slow_pk_off_oob", O_REV, 0, 0, 0, _patch_word(valid_cd, 0x04, lambda _v: 2596)))
    recs.append(("wire/slow_pk_len_oob", O_REV, 0, 0, 0, _patch_word(valid_cd, 0x64, lambda _v: 2596 - 0x84 + 1)))
    recs.append(("wire/slow_msg_off_oob", O_REV, 0, 0, 0, _patch_word(valid_cd, 0x24, lambda _v: 2596)))
    recs.append(("wire/slow_msg_len_oob", O_REV, 0, 0, 0, _patch_word(valid_cd, 0xC4, lambda _v: 2596 - 0xE4 + 1)))
    recs.append(("wire/slow_sig_off_oob", O_REV, 0, 0, 0, _patch_word(valid_cd, 0x44, lambda _v: 2596)))
    recs.append(("wire/slow_sig_len_oob", O_REV, 0, 0, 0, _patch_word(valid_cd, 0x124, lambda _v: 2596 - 0x144 + 1)))

    # Simultaneous cancelling pairs that expose OR -> XOR mutations in both fast path and @slow_validate.
    p_pk_msg_off = _patch_word(_patch_word(valid_cd, 0x04, lambda v: v ^ 1), 0x24, lambda v: v ^ 1)
    recs.append(("wire/pair_bad_pk_msg_off", O_REV, 0, 0, 0, p_pk_msg_off))
    p_msg_sig_off = _patch_word(_patch_word(valid_cd, 0x24, lambda v: v ^ 1), 0x44, lambda v: v ^ 1)
    recs.append(("wire/pair_bad_msg_sig_off", O_REV, 0, 0, 0, p_msg_sig_off))
    p_sig_off_pk_len = _patch_word(_patch_word(valid_cd, 0x44, lambda v: v ^ 1), 0x64, lambda v: v ^ 1)
    recs.append(("wire/pair_bad_sig_off_pk_len", O_REV, 0, 0, 0, p_sig_off_pk_len))
    p_pk_msg_len = _patch_word(_patch_word(valid_cd, 0x64, lambda v: v ^ 1), 0xC4, lambda v: v ^ 1)
    recs.append(("wire/pair_bad_pk_msg_len", O_FALSE, 0, 0, 0, p_pk_msg_len))
    p_msg_sig_len = _patch_word(_patch_word(valid_cd, 0xC4, lambda v: v ^ 1), 0x124, lambda v: v ^ 1)
    recs.append(("wire/pair_bad_msg_sig_len", O_FALSE, 0, 0, 0, p_msg_sig_len))
    p_sig_len_pk_pad = _patch_byte(_patch_word(valid_cd, 0x124, lambda v: v ^ 1), 0xC3, 1)
    recs.append(("wire/pair_sig_len_pk_pad", O_FALSE, 0, 0, 0, p_sig_len_pk_pad))
    p_pk_msg_pad = _patch_byte(_patch_byte(valid_cd, 0xC3, 1), 0x123, 1)
    recs.append(("wire/pair_pk_msg_pad", O_REV, 0, 0, 0, p_pk_msg_pad))
    p_msg_sig_pad = _patch_byte(_patch_byte(valid_cd, 0x123, 1), 0xA23, 1)
    recs.append(("wire/pair_msg_sig_pad", O_REV, 0, 0, 0, p_msg_sig_pad))
    return recs


def build_case_batch():
    """Combines wire sentinels with all canonical EVM corpus records (strict suite inventory)."""
    cases = replay_encode.load_jsonl_cases([os.path.join(ROOT, "vectors", "verify")], strict_suites=True)
    by_id = {}
    corpus_recs = []
    for obj in cases:
        rec = replay_encode.case_to_evm_record(obj)
        by_id[rec[0]] = rec
        corpus_recs.append(rec)

    priority_ids = [
        "valid/leaf_01020304",
        "valid/leaf_89abcdef",
        "valid/leaf_ffffffff",
        "valid/leaf_00000000",
        "codeword/sum_159_leaf_00000000",
        "codeword/sum_161_leaf_00000000",
        "codeword/sum_128_leaf_89abcdef",
        "root/changed_byte_19_bit_3_leaf_89abcdef",
        "root/node_31_leaf_89abcdef",
    ]
    wire_recs = build_wire_sentinels(by_id["valid/leaf_01020304"][5])
    ordered = []
    added = set()
    for cid in priority_ids:
        check(cid in by_id, f"missing priority vector {cid}")
        ordered.append(by_id[cid])
        added.add(cid)
    ordered.extend(wire_recs)
    for cid in ("length/empty_signature", "length/without_last_byte", "length/more_1_zero"):
        check(cid in by_id, f"missing length vector {cid}")
        ordered.append(by_id[cid])
        added.add(cid)
    for rec in corpus_recs:
        if rec[0] not in added:
            ordered.append(rec)
            added.add(rec[0])
    return ordered


def main():
    runtime = load_verified_runtime()
    mutants = build_mutants(runtime)
    cases = build_case_batch()

    os.makedirs(os.path.join(EVM_DIR, "cache"), exist_ok=True)
    pid = os.getpid()
    rel_mut = f"cache/semantic_mutants_{pid}.bin"
    rel_cases = f"cache/semantic_cases_{pid}.bin"
    full_mut = os.path.join(EVM_DIR, rel_mut)
    full_cases = os.path.join(EVM_DIR, rel_cases)
    forge = os.environ.get("FORGE", "forge")

    try:
        with open(full_mut, "wb") as f:
            f.write(pack_mutants(mutants))
        with open(full_cases, "wb") as f:
            f.write(replay_encode.pack_batch(cases))
        env = dict(os.environ, LEANXMSS_MUTANTS_BIN=rel_mut, LEANXMSS_MUTANT_CASES_BIN=rel_cases)
        run = subprocess.run(
            [forge, "test", "-vv", "--match-path", "test/SemanticMutantsReplay.t.sol"],
            cwd=EVM_DIR, env=env, capture_output=True, text=True,
        )
    finally:
        for p in (full_mut, full_cases):
            if os.path.exists(p):
                os.remove(p)

    if run.returncode != 0:
        raise RuntimeError(f"SemanticMutantsReplay runner failed:\n{run.stdout[-4000:]}{run.stderr[-4000:]}")

    results = {}
    for line in run.stdout.splitlines():
        m = re.search(r"mutant_result:\s*(\S+)\s+(\S+)\s+(.*)", line)
        if m:
            results[m.group(1)] = (m.group(2), m.group(3).strip())

    check(results.get("__baseline__", (None,))[0] == "BASELINE_OK",
          f"canonical baseline check failed or missing: {results.get('__baseline__')}")

    semantic_kills = []
    obligation_mismatches = []
    halt_kills = []
    gas_only = []
    survivors = []
    runner_errors = []

    for mid, stage, pc, _orig, _mut, want_pfx, allowed_got, want_out, desc, _ret in SEMANTIC_MUTANTS:
        if mid not in results:
            runner_errors.append((mid, "missing result log"))
            continue
        status, detail = results[mid]
        if status == "SEMANTIC_KILL":
            m_det = re.match(r"case=(\S+)\s+got=(\d+)\s+want=(\d+)", detail)
            if not m_det:
                runner_errors.append((mid, f"malformed kill detail: {detail}"))
                continue
            k_case, k_got, k_want = m_det.group(1), int(m_det.group(2)), int(m_det.group(3))
            if k_case.startswith(want_pfx) and k_got in allowed_got and k_want == want_out:
                semantic_kills.append((mid, stage, pc, detail, desc))
            else:
                obligation_mismatches.append(
                    (mid, stage, pc, detail, f"expected prefix={want_pfx!r} got in {allowed_got} want={want_out}")
                )
        elif status == "HALT_KILL":
            halt_kills.append((mid, stage, pc, detail, desc))
        elif status == "GAS_ONLY_DIFF":
            gas_only.append((mid, stage, pc, detail, desc))
        elif status == "SURVIVED":
            survivors.append((mid, stage, pc, detail, desc))
        else:
            runner_errors.append((mid, f"{status} {detail}"))

    total = len(SEMANTIC_MUTANTS)
    print(f"Semantic mutation controls against pinned runtime {PINNED_RUNTIME_SHA256[:16]}... "
          f"({len(cases)} replay cases, {total} mutants):")
    for mid, stage, pc, detail, _desc in semantic_kills:
        print(f"  [KILL] {mid:36s} ({stage:6s} @0x{pc:03x}) -> {detail}")
    for mid, stage, pc, detail, reason in obligation_mismatches:
        print(f"  [OBL!] {mid:36s} ({stage:6s} @0x{pc:03x}) -> {detail} ({reason})")
    for mid, stage, pc, detail, desc in halt_kills:
        print(f"  [HALT] {mid:36s} ({stage:6s} @0x{pc:03x}) -> {detail} ({desc})")
    for mid, stage, pc, detail, desc in gas_only:
        print(f"  [GAS!] {mid:36s} ({stage:6s} @0x{pc:03x}) -> {detail} ({desc})")
    for mid, stage, pc, detail, desc in survivors:
        print(f"  [SURV] {mid:36s} ({stage:6s} @0x{pc:03x}) -> {detail} ({desc})")
    for mid, detail in runner_errors:
        print(f"  [ERR!] {mid:36s} -> {detail}")

    print(f"Summary: semantic_kills={len(semantic_kills)}/{total}, obligation_mismatches={len(obligation_mismatches)}, "
          f"halt_kills={len(halt_kills)}, gas_only_diffs={len(gas_only)}, survivors={len(survivors)}, "
          f"runner_errors={len(runner_errors)}")
    check(
        len(semantic_kills) == total
        and not obligation_mismatches
        and not halt_kills
        and not gas_only
        and not survivors
        and not runner_errors,
        f"mutation control gate failed: {len(semantic_kills)}/{total} obligation-matched semantic kills",
    )
    print(f"ok: 100% obligation-matched semantic kill rate ({total}/{total}) verified against unmodified baseline")


if __name__ == "__main__":
    main()
