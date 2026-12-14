#!/usr/bin/env python3
"""Checks that the repository is consistent. Exits 1 and lists what differs.

    python3 scripts/check.py            (needs pycryptodome and solc 0.8.39; no Foundry required)
    python3 scripts/check.py --write    writes the generated files instead of comparing them
    python3 scripts/check.py --built    records the Lean sources as built: run it after `lake build` succeeds

- the message context is the same in formal/Scheme/Spec.lean, evm/xmss.py and scripts/scheme.py;
- the generated files are what their generators give now: the EVM Yul/Solidity sources, embeddable and standalone
  bytecodes, manifest, Solidity library/deployer, tests (evm/gen.py), and formal/StatementsCheck.lean;
- the linked bytecodes pass full-CFG checks, emitted codeword-branch checks, structural pass-independence verification,
  and static Prague EVM gas analysis;
- evm/gas.json metadata, artifact hashes, static bounds, linear gas models (exact algebraic equivalence to the static
  bytecode model on every valid codeword), all 5 test-vector gas/zero-byte measurements, and empirical sample/rejected
  summary invariants are consistent;
- the Lean sources are the ones built last (formal/BUILT).

The proofs are checked by `lake build`, not here: it also runs formal/AxiomsCheck.lean (the theorems use no
`sorry` and no axiom beyond Lean's three). formal/StatementsCheck.lean states the security level, the
parameters, the message context and the costs to Lean, which fails to build if a theorem or a definition
differs.
"""

import glob
import hashlib
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path[:0] = [HERE, os.path.join(ROOT, "evm")]
import gen
import scheme as S

errors = []


def check(ok, what):
    if not ok:
        errors.append(what)


def read(*path):
    return open(os.path.join(ROOT, *path)).read()


# ---------------------------------------------------------------- formal/BUILT: the Lean sources of the last build

FORMAL = os.path.join(ROOT, "formal")
sources = sorted(p for p in glob.glob(os.path.join(FORMAL, "**", "*.lean"), recursive=True) if "/.lake/" not in p)
built = hashlib.sha256(b"".join(open(p, "rb").read() for p in sources)).hexdigest() + "\n"
if "--built" in sys.argv:
    open(os.path.join(FORMAL, "BUILT"), "w").write(built)
    sys.exit(0)
check(os.path.exists(os.path.join(FORMAL, "BUILT")) and read("formal", "BUILT") == built,
      "formal/ changed since the build that formal/BUILT records: build it, then `scripts/check.py --built`")

# ---------------------------------------------------------------- the message context

# The specification's context, xmss.py's (which the vectors are signed with, and from which StatementsCheck's pins of
# CONTEXT and FRAME are generated) and the cost model's frame must be the same.
context = re.search(r'^def CONTEXT : Bytes := "([^"]*)"\.toUTF8\.toList$', read("formal", "Scheme", "Spec.lean"), re.M)
check(context is not None and gen.xmss.CONTEXT == context.group(1).encode()
      and gen.xmss.FRAME == bytes([0, len(gen.xmss.CONTEXT)]) + gen.xmss.CONTEXT and len(gen.xmss.FRAME) == S.FRAME,
      "the context of formal/Scheme/Spec.lean, evm/xmss.py and scripts/scheme.py differ")

# ---------------------------------------------------------------- the generated files

# formal/StatementsCheck.lean is scripts/StatementsCheck.lean.in with the model's figures in place of its @NAME@.
parameters = dict(N=S.N, V=S.CHAINS, W=S.CHAIN_LENGTH, T=S.TARGET_SUM, H=S.H, CACHED=S.CACHED,
                  MSG_LEN=S.MESSAGE, SIG=S.SIZE, ATTEMPTS=S.ATTEMPTS)
figures = {
    "BITS": S.BITS, "KEYGEN": S.keygen(), "VERIFY": S.VERIFY,
    "SIGN_WITHIN": S.sign_within(160),
    "PARAMETERS": "".join(f"example : leanXMSS.Spec.{f} = {v} := rfl\n" for f, v in parameters.items())
    # the message context, and its frame byte by byte (evm/xmss.py's, which the vectors are signed with)
    + f"example : leanXMSS.Spec.CONTEXT = \"{gen.xmss.CONTEXT.decode()}\".toUTF8.toList := rfl\n"
    + "example : leanXMSS.Spec.FRAME =\n    [%s] := by\n  decide +kernel\n"
    % ", ".join("0x%02x" % b for b in gen.xmss.FRAME),
}
statements = read("scripts", "StatementsCheck.lean.in")
for name, value in figures.items():
    statements = statements.replace("@%s@" % name, str(value))

evm_files, vectors = gen.artifacts_and_vectors()
generated = {"formal/StatementsCheck.lean": statements}
generated.update(evm_files)

if "--write" in sys.argv:
    for path, text in generated.items():
        full = os.path.join(ROOT, path)
        os.makedirs(os.path.dirname(full), exist_ok=True)
        if not os.path.exists(full) or read(path) != text:
            open(full, "w").write(text)
            print("written:", path)
    sys.exit(0)

stale_generated = False
for path, text in generated.items():
    now = read(path) if os.path.exists(os.path.join(ROOT, path)) else ""
    if now != text:
        stale_generated = True
        lines = [i + 1 for i, (a, b) in enumerate(zip(now.split("\n"), text.split("\n"))) if a != b]
        where = "from line %d" % lines[0] if lines else "the lengths differ"
        check(False, f"{path} is stale ({where}): `scripts/check.py --write`")

# Never execute PragueVM on stale/untrusted disk hex; stop here if generated artifacts differ.
if stale_generated:
    print("\n".join("DIFFERS: " + e for e in errors))
    sys.exit(1)

# ---------------------------------------------------------------- evm/gas.json full schema, hashes, static & empirical checks

gas = json.loads(read("evm", "gas.json"))
manifest = json.loads(read("evm", "bytecode", "leanxmss.json"))
core_blob = bytes.fromhex(read("evm", "bytecode", "leanxmss.hex").strip())
standalone_rt = bytes.fromhex(read("evm", "bytecode", "leanxmss_standalone.hex").strip())
raw_host = gen._build_raw_host_py(core_blob)
static_bounds = gen.compute_static_gas_bounds(core_blob, standalone_rt)

# Top-level metadata and scheme parameters
check(isinstance(gas.get("forge"), str) and bool(re.match(r"^\d+\.\d+\.\d+", gas["forge"])),
      f"evm/gas.json invalid forge version: {gas.get('forge')!r}")
check(gas.get("verifier") == "LeanXmss"
      and gas.get("solc") == gen.SOLC_VERSION
      and gas.get("solc_commit") == manifest["solc_commit"]
      and gas.get("evm_version") == gen.EVM_VERSION
      and gas.get("n") == S.N
      and gas.get("height") == S.H
      and gas.get("wots") == [S.CHAINS, S.CHAIN_LENGTH, S.TARGET_SUM]
      and gas.get("signature_bytes") == S.SIZE
      and gas.get("calldata_bytes") == S.CALLDATA
      and gas.get("raw_calldata_bytes") == gen.RAW_CALLDATA
      and gas.get("hash_calls") == S.VERIFY_CALLS
      and gas.get("permutations") == S.VERIFY
      and gas.get("bytecode_bytes") == manifest["byte_length"]
      and gas.get("standalone_bytecode_bytes") == manifest["standalone_byte_length"]
      and gas.get("standalone_initcode_bytes") == manifest["standalone_initcode_byte_length"]
      and gas.get("memory_end") == gen.MEMORY_END,
      "evm/gas.json scheme parameters or metadata differ from current scheme/manifest: `evm/gen.py --measure`")

# File hashes
check(gas.get("core_yul_sha256") == gen.file_sha256("yul", "LeanXmssCore.yul")
      and gas.get("core_bytecode_sha256") == manifest["sha256"]
      and gas.get("standalone_yul_sha256") == gen.file_sha256("yul", "LeanXmssStandalone.yul")
      and gas.get("standalone_bytecode_sha256") == manifest["standalone_sha256"]
      and gas.get("standalone_initcode_sha256") == manifest["standalone_initcode_sha256"]
      and gas.get("interface_sha256") == gen.file_sha256("src", "ILeanXmss.sol")
      and gas.get("library_sha256") == gen.file_sha256("src", "LeanXmss.sol")
      and gas.get("deployer_sha256") == gen.file_sha256("src", "LeanXmssDeployer.sol")
      and gas.get("test_sha256") == gen.file_sha256("test", "LeanXmss.t.sol")
      and gas.get("embed_test_sha256") == gen.file_sha256("test", "LeanXmssEmbed.t.sol")
      and gas.get("gen_sha256") == gen.file_sha256("gen.py")
      and gas.get("foundry_toml_sha256") == gen.file_sha256("foundry.toml"),
      "evm/gas.json hashes are stale: `evm/gen.py --measure`")

# Exact top-level static bounds
check(gas.get("core_execution_gas") == static_bounds["core_only"]
      and gas.get("embedded_runtime_gas") == static_bounds["embedded"]["runtime_gas"]
      and gas.get("standalone_runtime_gas") == static_bounds["standalone"]["runtime_gas"]
      and gas.get("embedded_execution_gas") == static_bounds["embedded"]["warm_call_gas"]
      and gas.get("execution_gas") == static_bounds["standalone"]["warm_call_gas"],
      "evm/gas.json top-level gas bounds disagree with recomputed static bounds: `evm/gen.py --measure`")

# Replay all 5 test vectors in PragueVM to check vector gas and calldata zero-byte counts exactly
vec_sa_gas, vec_em_gas, vec_zeros = [], [], []
for _, pk, e, m, sig in vectors:
    cd_sa = gen.call(pk, e, m, sig)
    cd_em = gen.raw_call(pk, e, m, sig)
    vm_sa = gen.PragueVM(standalone_rt, calldata=cd_sa)
    vm_em = gen.PragueVM(raw_host, calldata=cd_em)
    check(vm_sa.run() == "RETURN" and vm_sa.ret == (1).to_bytes(32, "big"), "PragueVM standalone rejected valid vector")
    check(vm_em.run() == "RETURN" and vm_em.ret == (1).to_bytes(32, "big"), "PragueVM raw host rejected valid vector")
    vec_sa_gas.append(vm_sa.gas + gen.WARM_CALL_GAS)
    vec_em_gas.append(vm_em.gas + gen.WARM_CALL_GAS)
    vec_zeros.append(cd_sa.count(0))

check(gas.get("calldata_zero_bytes_of_each_vector") == vec_zeros,
      f"evm/gas.json calldata_zero_bytes_of_each_vector mismatch: expected {vec_zeros}")


def check_section(name, sec, static_info, expected_vec_gas):
    if not isinstance(sec, dict):
        check(False, f"evm/gas.json missing section {name}")
        return
    check(sec.get("execution_gas") == static_info["warm_call_gas"]
          and sec.get("runtime_gas") == static_info["runtime_gas"]
          and sec.get("static_proof") == static_info,
          f"evm/gas.json {name} static bounds disagree with recomputed static proof")
    # Linear model validation + exact algebraic equivalence to static bytecode model over every valid codeword
    model = sec.get("execution_gas_model", {})
    try:
        base = model["base"]
        check(isinstance(base, int), f"{name}.execution_gas_model.base is not int")
        cost = gen.expand_runs(model["digit_costs"])
        bound, worst = gen.gas_bound(base, cost)
        worst_str = "".join(map(str, worst))
        check(bound == static_info["warm_call_gas"],
              f"{name} empirical model bound {bound} != static bound {static_info['warm_call_gas']}")
        check(model.get("worst_digits") == worst_str,
              f"{name} worst_digits mismatch")
        static_lanes = gen.expand_runs(static_info["lane_surcharges"])
        gen.check_linear_model_equivalence(base, cost, static_info["base_all_zeros_warm_gas"], static_lanes)
    except Exception as exc:
        check(False, f"evm/gas.json {name}.execution_gas_model invalid: {exc}")

    # Exact vector gas match
    check(sec.get("execution_gas_of_each_vector") == expected_vec_gas,
          f"evm/gas.json {name}.execution_gas_of_each_vector mismatch: expected {expected_vec_gas}")

    # Empirical sample bounds
    samp = sec.get("execution_gas_sample", {})
    lo, hi = static_info["min_warm_call_gas"], static_info["warm_call_gas"]
    check(isinstance(samp, dict)
          and samp.get("signatures") == gen.GAS_SAMPLE
          and all(isinstance(samp.get(k), int) for k in ("least", "mean", "largest"))
          and lo <= samp["least"] <= samp["mean"] <= samp["largest"] <= hi,
          f"evm/gas.json {name}.execution_gas_sample out of proven range [{lo}, {hi}]: {samp}")

    # Rejected call bounds
    rej = sec.get("execution_gas_rejected", {})
    expected_cw_rej = static_info["codeword_reject_runtime_gas"] + gen.WARM_CALL_GAS
    check(isinstance(rej, dict)
          and rej.get("randomizers") == gen.REJECTED_RANDOMIZERS
          and isinstance(rej.get("least_digit_sum"), int) and 0 <= rej["least_digit_sum"] < S.TARGET_SUM
          and rej.get("at_the_least_digit_sum") == expected_cw_rej
          and isinstance(rej.get("at_the_root"), int) and lo <= rej["at_the_root"] <= hi,
          f"evm/gas.json {name}.execution_gas_rejected invalid: {rej} (expected cw reject {expected_cw_rej}, root in [{lo}, {hi}])")


check_section("standalone", gas.get("standalone"), static_bounds["standalone"], vec_sa_gas)
check_section("embedded", gas.get("embedded"), static_bounds["embedded"], vec_em_gas)

if errors:
    print("\n".join("DIFFERS: " + e for e in errors))
    sys.exit(1)
print("ok: generated files, bytecode invariants, static gas bounds, evm/gas.json, and formal/BUILT are current")
