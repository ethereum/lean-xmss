#!/usr/bin/env python3
"""Targeted semantic bytecode mutation controls for the 905-byte leanXMSS EVM verifier.

    python3 evm/scripts/semantic_mutants.py

Pins `evm/bytecode/leanxmss.hex` by its raw binary SHA-256 and `LeanXmss.sol` `RUNTIME_CODEHASH`,
validates instruction boundaries & stack-arity preservation for every mutant, verifies the
unmodified baseline runtime across the full case suite first, then evaluates each mutant's
explicit witness case first (falling back to the remaining corpus for survivors).
"""

from dataclasses import dataclass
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

PINNED_RUNTIME_SHA256 = "c56ac4d5c349f8ca5b84ef0606e9eda7fae52d89c7a9c14c2e9fb550b56a129d"
PINNED_RUNTIME_LEN = 905

MUTANTS_MAGIC = b"LXMT"
MUTANTS_VERSION = 2

O_TRUE = replay_encode.OUTCOME_TRUE
O_FALSE = replay_encode.OUTCOME_FALSE
O_REV = replay_encode.OUTCOME_REVERT_EMPTY
O_OTHER = 5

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


@dataclass(frozen=True)
class Mutant:
    id: str
    stage: str
    pc: int
    orig: str
    mut: str
    desc: str
    witness: str = "valid/leaf_01020304"
    allowed_got: tuple = (O_FALSE,)
    want: int = O_TRUE
    is_retarget: bool = False


SEMANTIC_MUTANTS = [
    # --- Stage A: Entry & fast-path ABI decoder / wire guards ---
    Mutant("abi_skip_callvalue", "abi", 0x000, "34", "5f", "CALLVALUE -> PUSH0",
           "wire/nonzero_callvalue_1wei", (O_TRUE,), O_REV),
    Mutant("abi_tighten_head_min", "abi", 0x007, "64", "65", "head min cds 0x64 -> 0x65",
           "wire/head_100_zero_offsets", (O_REV,), O_FALSE),
    Mutant("abi_selector_bit", "abi", 0x016, "a1", "a0", "flip bit 0 of verify selector",
           allowed_got=(O_REV,)),
    Mutant("abi_wrong_canonical_size", "abi", 0x01E, "0a24", "0a23", "canonical length 2596 -> 2595",
           "wire/body_2595", (O_FALSE, O_TRUE), O_REV),
    Mutant("abi_wrong_pk_off", "abi", 0x025, "60", "61", "canonical pk offset 0x60 -> 0x61", allowed_got=(O_REV,)),
    Mutant("abi_wrong_msg_off", "abi", 0x02C, "c0", "c1", "canonical msg offset 0xc0 -> 0xc1", allowed_got=(O_REV,)),
    Mutant("abi_fast_or_to_xor_msg_off", "abi", 0x02E, "17", "18", "fast-path pk_off|msg_off OR -> XOR",
           "wire/pair_bad_pk_msg_off", (O_TRUE,), O_REV),
    Mutant("abi_wrong_sig_off", "abi", 0x033, "0120", "0121", "canonical sig offset 0x120 -> 0x121", allowed_got=(O_REV,)),
    Mutant("abi_fast_or_to_xor_sig_off", "abi", 0x036, "17", "18", "fast-path msg_off|sig_off OR -> XOR",
           "wire/pair_bad_msg_sig_off", (O_TRUE,), O_REV),
    Mutant("abi_fast_pk_len", "abi", 0x03B, "28", "29", "fast-path pk_len 40 -> 41", allowed_got=(O_REV,)),
    Mutant("abi_fast_or_to_xor_pk_len", "abi", 0x03D, "17", "18", "fast-path sig_off|pk_len OR -> XOR",
           "wire/pair_bad_sig_off_pk_len", (O_TRUE,), O_REV),
    Mutant("abi_fast_msg_len", "abi", 0x042, "28", "29", "fast-path msg_len 40 -> 41", allowed_got=(O_REV,)),
    Mutant("abi_fast_or_to_xor_msg_len", "abi", 0x044, "17", "18", "fast-path pk_len|msg_len OR -> XOR",
           "wire/pair_bad_pk_msg_len", (O_TRUE,), O_FALSE),
    Mutant("abi_fast_sig_len", "abi", 0x04A, "08d8", "08d9", "fast-path sig_len 2264 -> 2265", allowed_got=(O_REV,)),
    Mutant("abi_fast_or_to_xor_sig_len", "abi", 0x04D, "17", "18", "fast-path msg_len|sig_len OR -> XOR",
           "wire/pair_bad_msg_sig_len", (O_TRUE,), O_FALSE),
    Mutant("abi_drop_pk_pad", "abi", 0x052, "40", "48", "pk pad shr 64 -> 72",
           "wire/dirty_pk_pad_last", (O_TRUE,), O_REV),
    Mutant("abi_fast_or_to_xor_pk_pad", "abi", 0x054, "17", "18", "fast-path sig_len|pk_pad OR -> XOR",
           "wire/pair_sig_len_pk_pad", (O_TRUE,), O_FALSE),
    Mutant("abi_drop_msg_pad", "abi", 0x05A, "40", "48", "msg pad shr 64 -> 72",
           "wire/dirty_msg_pad_last", (O_TRUE,), O_REV),
    Mutant("abi_fast_or_to_xor_msg_pad", "abi", 0x05C, "17", "18", "fast-path pk_pad|msg_pad OR -> XOR",
           "wire/pair_pk_msg_pad", (O_TRUE,), O_REV),
    Mutant("abi_drop_sig_pad", "abi", 0x062, "c0", "c8", "sig pad shr 192 -> 200",
           "wire/dirty_sig_pad_last", (O_TRUE,), O_REV),
    Mutant("abi_fast_or_to_xor_sig_pad", "abi", 0x064, "17", "18", "fast-path msg_pad|sig_pad OR -> XOR",
           "wire/pair_msg_sig_pad", (O_TRUE,), O_REV),

    # --- Stage B: Cold-path @slow_validate dynamic-ABI guards ---
    Mutant("slow_pk_off_gt_to_eq", "slow", 0x317, "11", "14", "slow_validate pk_off GT -> EQ",
           "wire/slow_pk_off_oob", (O_FALSE,), O_REV),
    Mutant("slow_pk_len_gt_to_eq", "slow", 0x328, "11", "14", "slow_validate pk_len GT -> EQ",
           "wire/slow_pk_len_oob", (O_FALSE,), O_REV),
    Mutant("slow_pk_len_40_to_41", "slow", 0x32E, "28", "29", "slow_validate pk_len 40 -> 41",
           "wire/dirty_pk_pad_last", (O_FALSE,), O_REV),
    Mutant("slow_msg_off_gt_to_eq", "slow", 0x338, "11", "14", "slow_validate msg_off GT -> EQ",
           "wire/slow_msg_off_oob", (O_FALSE,), O_REV),
    Mutant("slow_msg_len_gt_to_eq", "slow", 0x349, "11", "14", "slow_validate msg_len GT -> EQ",
           "wire/slow_msg_len_oob", (O_FALSE,), O_REV),
    Mutant("slow_msg_len_40_to_41", "slow", 0x34F, "28", "29", "slow_validate msg_len 40 -> 41",
           "wire/dirty_pk_pad_last", (O_FALSE,), O_REV),
    Mutant("slow_or_to_xor_pk_msg", "slow", 0x351, "17", "18", "slow_validate pk_bad|msg_bad OR -> XOR",
           "wire/pair_bad_pk_msg_len", (O_REV,), O_FALSE),
    Mutant("slow_sig_off_gt_to_eq", "slow", 0x35A, "11", "14", "slow_validate sig_off GT -> EQ",
           "wire/slow_sig_off_oob", (O_FALSE,), O_REV),
    Mutant("slow_sig_len_gt_to_eq", "slow", 0x36B, "11", "14", "slow_validate sig_len GT -> EQ",
           "wire/slow_sig_len_oob", (O_FALSE,), O_REV),
    Mutant("slow_sig_len_2264_to_2265", "slow", 0x371, "08d8", "08d9", "slow_validate sig_len 2264 -> 2265",
           "wire/dirty_pk_pad_last", (O_FALSE,), O_REV),
    Mutant("slow_or_to_xor_sig", "slow", 0x374, "17", "18", "slow_validate bad1|sig_bad OR -> XOR",
           "wire/pair_bad_msg_sig_len", (O_REV,), O_FALSE),

    # --- Stage C: Message digest & codeword digit-sum reducer ---
    Mutant("digest_e_shr_224", "digest", 0x06E, "e0", "d8", "leaf index e shr 224 -> 216"),
    Mutant("digest_p_clean_shr", "digest", 0x07E, "60", "58", "P cleanup shr 96 -> 88"),
    Mutant("digest_frame_const", "digest", 0x090, "4d", "4c", "corrupt FRAME_WORD byte"),
    Mutant("digest_m1_e_shift", "digest", 0x0B8, "a0", "98", "e << 160 -> 152 in message digest"),
    Mutant("digest_len_0x7c", "digest", 0x0C0, "7c", "7b", "digest keccak len 0x7c -> 0x7b"),
    Mutant("digit_shr_96_to_88", "digit", 0x0C5, "60", "58", "digit reducer shr 96 -> 88"),
    Mutant("digit_shr_96_to_104", "digit", 0x0C5, "60", "68", "digit reducer shr 96 -> 104"),
    Mutant("digit_mask_2bit", "digit", 0x0D0, "33", "32", "corrupt MASK_2BIT"),
    Mutant("digit_mask_4bit", "digit", 0x0F0, "0f", "0e", "corrupt MASK_4BIT", witness="valid/leaf_89abcdef"),
    Mutant("digit_byte_ones", "digit", 0x105, "01", "00", "drop byte from MUL_SUM8"),
    Mutant("digit_byte_idx", "digit", 0x117, "0c", "0d", "sum BYTE index 12 -> 13"),
    Mutant("codeword_target_sum_161", "digit", 0x11A, "a0", "a1", "target_sum 160 -> 161"),
    Mutant("codeword_target_sum_128", "digit", 0x11A, "a0", "80", "target_sum 160 -> 128"),
    Mutant("codeword_xor_to_lt", "digit", 0x11B, "18", "10", "codeword check XOR -> LT",
           "codeword/sum_159_leaf_00000000", (O_TRUE,), O_FALSE),
    Mutant("codeword_xor_to_gt", "digit", 0x11B, "18", "11", "codeword check XOR -> GT",
           "codeword/sum_161_leaf_00000000", (O_TRUE,), O_FALSE),
    Mutant("branch_retarget_codeword_to_revert", "digit", 0x11D, "037d", "0385", "retarget @return_false -> @do_revert",
           "codeword/sum_159_leaf_00000000", (O_REV,), O_FALSE, is_retarget=True),

    # --- Stage D: WOTS+C chains, 4-lane dispatch & leaf compression ---
    Mutant("wots_e_hi_shift", "wots", 0x122, "10", "18", "e >> 16 -> 24 in chain/leaf header"),
    Mutant("wots_e_lo_shift", "wots", 0x128, "f0", "e8", "e << 240 -> 232 in chain/leaf header"),
    Mutant("wots_swap_buf_pos", "wots", 0x12F, "02", "01", "MEM_X chain pos 2 -> 1"),
    Mutant("wots_leaf_type", "wots", 0x152, "01", "02", "TYP_WOTS_PK 1 -> 2"),
    Mutant("wots_digest_byte_shift", "wots", 0x15F, "02", "03", "digest byte shift i >> 2 -> 3"),
    Mutant("wots_lane0_mask", "wots", 0x171, "40", "80", "lane 0 threes mask 0x40 -> 0x80"),
    Mutant("wots_lane0_and_to_lt", "wots", 0x172, "16", "10", "lane 0 threes guard AND -> LT", witness="valid/leaf_ffffffff"),
    Mutant("wots_lane0_mstore8_off", "wots", 0x1A6, "25", "24", "lane 0 MSTORE8 offset 0x25 -> 0x24"),
    Mutant("wots_lane3_mask", "wots", 0x258, "01", "02", "lane 3 threes mask 0x01 -> 0x02"),
    Mutant("wots_loop_bound_76", "wots", 0x2A7, "50", "4c", "WOTS loop bound 80 -> 76"),
    Mutant("wots_leaf_size", "wots", 0x2B2, "6a", "56", "leaf hash size 0x66a -> 0x656"),

    # --- Stage E: Merkle climb, final 20-byte root comparison & return width ---
    Mutant("merkle_tree_type", "merkle", 0x2B8, "02", "01", "TYP_TREE 2 -> 1"),
    Mutant("merkle_parent_shift", "merkle", 0x2C7, "b0", "a8", "Merkle parent << 176 -> 168"),
    Mutant("merkle_level_shift", "merkle", 0x2CB, "d0", "c8", "Merkle lvl << 208 -> 200"),
    Mutant("merkle_drop_lr_xor", "merkle", 0x2D6, "14", "00", "drop L/R sibling offset 0x14 -> 0x00"),
    Mutant("merkle_sibling_copy_len", "merkle", 0x2EB, "14", "13", "sibling CALLDATACOPY len 20 -> 19"),
    Mutant("merkle_loop_bound_32", "merkle", 0x2F8, "21", "20", "Merkle loop bound 33 -> 32"),
    Mutant("root_cd_offset", "merkle", 0x301, "98", "84", "CD_ROOT 0x98 -> 0x84 (compares against P)"),
    Mutant("root_shr_96_to_88", "merkle", 0x305, "60", "58", "final root shr 96 -> 88 (leaks tail)"),
    Mutant("root_shr_96_to_104", "merkle", 0x305, "60", "68", "final root shr 96 -> 104 (compares 19B)",
           "root/changed_byte_19_bit_3_leaf_89abcdef", (O_TRUE,), O_FALSE),
    Mutant("return_bool_width", "merkle", 0x30B, "20", "1f", "RETURN width 32 -> 31", allowed_got=(O_OTHER,)),
]


def check(cond, msg="semantic_mutants invariant failed"):
    if not cond:
        raise RuntimeError(msg)


def parse_instructions(runtime):
    opcode_pcs, push_spans, jumpdests = {}, [], set()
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
    runtime, _, _ = replay_encode.load_verified_runtime()
    raw_sha = hashlib.sha256(runtime).hexdigest()
    check(len(runtime) == PINNED_RUNTIME_LEN, f"leanxmss.hex len {len(runtime)} != {PINNED_RUNTIME_LEN}")
    check(raw_sha == PINNED_RUNTIME_SHA256, f"leanxmss.hex sha256 {raw_sha} != {PINNED_RUNTIME_SHA256}")
    return runtime


def build_mutants(runtime):
    """Returns `[("__baseline__", "", runtime), (id, witness_id, mutated_bytes), ...]`."""
    check(len(SEMANTIC_MUTANTS) == 69, "expected 69 mutation controls")
    opcode_pcs, push_spans, jumpdests = parse_instructions(runtime)
    out = [("__baseline__", "", runtime)]
    seen = {"__baseline__"}
    for m in SEMANTIC_MUTANTS:
        check(m.id not in seen, f"duplicate mutant id: {m.id}")
        seen.add(m.id)
        orig, mut = bytes.fromhex(m.orig), bytes.fromhex(m.mut)
        check(len(orig) == len(mut) > 0 and orig != mut, f"{m.id}: invalid mutation bytes")
        check(m.pc + len(orig) <= len(runtime), f"{m.id}: pc 0x{m.pc:x} out of range")
        actual = runtime[m.pc:m.pc + len(orig)]
        check(actual == orig, f"{m.id}: at 0x{m.pc:03x} expected {m.orig}, found {actual.hex()}")

        if any(lo <= m.pc and m.pc + len(orig) <= hi for lo, hi in push_spans):
            if m.is_retarget:
                dest = int.from_bytes(mut, "big")
                check(dest in jumpdests, f"{m.id}: retarget 0x{dest:04x} is not a legal JUMPDEST")
        else:
            check(len(orig) == 1 and m.pc in opcode_pcs and opcode_pcs[m.pc][1] == 1,
                  f"{m.id}: PC 0x{m.pc:03x} is neither inside a PUSH immediate nor a 1-byte opcode")
            orig_op, mut_op = orig[0], mut[0]
            check(orig_op in OPCODE_ARITY and mut_op in OPCODE_ARITY
                  and OPCODE_ARITY[orig_op] == OPCODE_ARITY[mut_op],
                  f"{m.id}: stack arity mismatch for 0x{orig_op:02x}->0x{mut_op:02x}")

        patched = bytearray(runtime)
        patched[m.pc:m.pc + len(mut)] = mut
        out.append((m.id, m.witness, bytes(patched)))
    check(len({code for _, _, code in out}) == len(out),
          "duplicate mutation bytecode")
    return out


def pack_mutants(mutants):
    body = bytearray()
    for mid, witness, code in mutants:
        id_b, w_b = mid.encode("utf-8"), witness.encode("utf-8")
        body.extend(struct.pack(">H", len(id_b)) + id_b + struct.pack(">H", len(w_b)) + w_b
                    + struct.pack(">I", len(code)) + code)
    return MUTANTS_MAGIC + struct.pack(">II", MUTANTS_VERSION, len(mutants)) + bytes(body)


def _patch_word(cd, off, fn):
    ba = bytearray(cd)
    val = int.from_bytes(ba[off:off + 32], "big")
    ba[off:off + 32] = fn(val).to_bytes(32, "big")
    return bytes(ba)


def _patch_byte(cd, off, val):
    ba = bytearray(cd)
    ba[off] = val
    return bytes(ba)


def build_wire_sentinels(valid_cd):
    P0 = replay_encode.PATH_ANY
    bad_sel = _patch_byte(valid_cd, 3, valid_cd[3] ^ 1)
    recs = [
        ("wire/nonzero_callvalue_1wei", O_REV, P0, 1, valid_cd),
        ("wire/head_100_zero_offsets", O_FALSE, P0, 0, valid_cd[:4] + b"\x00" * 96),
        ("wire/head_99", O_REV, P0, 0, valid_cd[:99]),
        ("wire/wrong_selector_bit0", O_REV, P0, 0, bad_sel),
        ("wire/body_2595", O_REV, P0, 0, valid_cd[:2595]),
    ]
    # Single-byte dirty padding and @slow_validate OOB bounds across all 3 ABI fields.
    for field, off_slot, len_slot, pad_byte, max_avail in (
        ("pk", 0x04, 0x64, 0xC3, 2596 - 0x84),
        ("msg", 0x24, 0xC4, 0x123, 2596 - 0xE4),
        ("sig", 0x44, 0x124, 0xA23, 2596 - 0x144),
    ):
        recs.append((f"wire/dirty_{field}_pad_last", O_REV, P0, 0, _patch_byte(valid_cd, pad_byte, 1)))
        recs.append((f"wire/slow_{field}_off_oob", O_REV, P0, 0, _patch_word(valid_cd, off_slot, lambda _v: 2596)))
        recs.append((f"wire/slow_{field}_len_oob", O_REV, P0, 0, _patch_word(valid_cd, len_slot, lambda _v, m=max_avail: m + 1)))

    # Simultaneous cancelling pairs that expose OR -> XOR mutations in both fast path and @slow_validate.
    for name, out, cd in (
        ("wire/pair_bad_pk_msg_off", O_REV, _patch_word(_patch_word(valid_cd, 0x04, lambda v: v ^ 1), 0x24, lambda v: v ^ 1)),
        ("wire/pair_bad_msg_sig_off", O_REV, _patch_word(_patch_word(valid_cd, 0x24, lambda v: v ^ 1), 0x44, lambda v: v ^ 1)),
        ("wire/pair_bad_sig_off_pk_len", O_REV, _patch_word(_patch_word(valid_cd, 0x44, lambda v: v ^ 1), 0x64, lambda v: v ^ 1)),
        ("wire/pair_bad_pk_msg_len", O_FALSE, _patch_word(_patch_word(valid_cd, 0x64, lambda v: v ^ 1), 0xC4, lambda v: v ^ 1)),
        ("wire/pair_bad_msg_sig_len", O_FALSE, _patch_word(_patch_word(valid_cd, 0xC4, lambda v: v ^ 1), 0x124, lambda v: v ^ 1)),
        ("wire/pair_sig_len_pk_pad", O_FALSE, _patch_byte(_patch_word(valid_cd, 0x124, lambda v: v ^ 1), 0xC3, 1)),
        ("wire/pair_pk_msg_pad", O_REV, _patch_byte(_patch_byte(valid_cd, 0xC3, 1), 0x123, 1)),
        ("wire/pair_msg_sig_pad", O_REV, _patch_byte(_patch_byte(valid_cd, 0x123, 1), 0xA23, 1)),
    ):
        recs.append((name, out, P0, 0, cd))
    return recs


def build_case_batch():
    cases = replay_encode.load_jsonl_cases([os.path.join(ROOT, "vectors", "verify")], strict_suites=True)
    corpus_recs = [replay_encode.case_to_evm_record(obj) for obj in cases]
    by_id = {rec[0]: rec for rec in corpus_recs}
    return corpus_recs + build_wire_sentinels(by_id["valid/leaf_01020304"][4])


def main():
    runtime = load_verified_runtime()
    mutants = build_mutants(runtime)
    cases = build_case_batch()
    case_ids = {rec[0] for rec in cases}
    for m in SEMANTIC_MUTANTS:
        check(m.witness in case_ids, f"{m.id}: declared witness {m.witness!r} not in case batch")

    os.makedirs(os.path.join(EVM_DIR, "cache"), exist_ok=True)
    pid = os.getpid()
    rel_mut, rel_cases = f"cache/semantic_mutants_{pid}.bin", f"cache/semantic_cases_{pid}.bin"
    full_mut, full_cases = os.path.join(EVM_DIR, rel_mut), os.path.join(EVM_DIR, rel_cases)
    forge = os.environ.get("FORGE", "forge")

    try:
        with open(full_mut, "wb") as f:
            f.write(pack_mutants(mutants))
        with open(full_cases, "wb") as f:
            f.write(replay_encode.pack_batch(cases))
        run = subprocess.run(
            [forge, "test", "-vv", "--match-path", "test/SemanticMutantsReplay.t.sol"],
            cwd=EVM_DIR,
            env=dict(os.environ, LEANXMSS_MUTANTS_BIN=rel_mut, LEANXMSS_MUTANT_CASES_BIN=rel_cases),
            capture_output=True, text=True,
        )
    finally:
        for p in (full_mut, full_cases):
            if os.path.exists(p):
                os.remove(p)

    if run.returncode != 0:
        raise RuntimeError(f"SemanticMutantsReplay runner failed:\n{run.stdout[-4000:]}{run.stderr[-4000:]}")

    results = {}
    for line in run.stdout.splitlines():
        match = re.search(r"mutant_result:\s*(\S+)\s+(\S+)\s+(.*)", line)
        if match:
            key = match.group(1)
            check(key not in results, f"duplicate mutant_result log for {key}")
            results[key] = (match.group(2), match.group(3).strip())

    base_res = results.get("__baseline__")
    check(base_res == ("BASELINE_OK", f"cases={len(cases)}"), f"baseline check mismatch: {base_res}")

    semantic_kills, obl_mismatches, halt_kills, gas_only, survivors, runner_errors = [], [], [], [], [], []
    for m in SEMANTIC_MUTANTS:
        if m.id not in results:
            runner_errors.append((m.id, "missing result log"))
            continue
        status, detail = results[m.id]
        if status == "SEMANTIC_KILL":
            m_det = re.match(r"case=(\S+)\s+got=(\d+)\s+want=(\d+)", detail)
            if not m_det:
                runner_errors.append((m.id, f"malformed kill detail: {detail}"))
                continue
            k_case, k_got, k_want = m_det.group(1), int(m_det.group(2)), int(m_det.group(3))
            if k_case == m.witness and k_got in m.allowed_got and k_want == m.want:
                semantic_kills.append((m, detail))
            else:
                obl_mismatches.append((m, detail, f"expected witness={m.witness!r} got in {m.allowed_got} want={m.want}"))
        elif status == "HALT_KILL":
            halt_kills.append((m, detail))
        elif status == "GAS_ONLY_DIFF":
            gas_only.append((m, detail))
        elif status == "SURVIVED":
            survivors.append((m, detail))
        else:
            runner_errors.append((m.id, f"{status} {detail}"))

    total = len(SEMANTIC_MUTANTS)
    print(f"Semantic mutation controls against pinned runtime {PINNED_RUNTIME_SHA256[:16]}... "
          f"({len(cases)} replay cases, {total} mutants):")
    for m, detail in semantic_kills:
        print(f"  [KILL] {m.id:36s} ({m.stage:6s} @0x{m.pc:03x}) -> {detail}")
    for m, detail, reason in obl_mismatches:
        print(f"  [OBL!] {m.id:36s} ({m.stage:6s} @0x{m.pc:03x}) -> {detail} ({reason})")
    for tag, bucket in (("HALT", halt_kills), ("GAS!", gas_only), ("SURV", survivors)):
        for m, detail in bucket:
            print(f"  [{tag}] {m.id:36s} ({m.stage:6s} @0x{m.pc:03x}) -> {detail} ({m.desc})")
    for mid, detail in runner_errors:
        print(f"  [ERR!] {mid:36s} -> {detail}")

    print(f"Summary: semantic_kills={len(semantic_kills)}/{total}, obligation_mismatches={len(obl_mismatches)}, "
          f"halt_kills={len(halt_kills)}, gas_only_diffs={len(gas_only)}, survivors={len(survivors)}, "
          f"runner_errors={len(runner_errors)}")
    check(len(semantic_kills) == total and not (obl_mismatches or halt_kills or gas_only or survivors or runner_errors),
          f"mutation control gate failed: {len(semantic_kills)}/{total} obligation-matched semantic kills")
    print(f"ok: 100% obligation-matched semantic kill rate ({total}/{total}) verified against unmodified baseline")


if __name__ == "__main__":
    main()
