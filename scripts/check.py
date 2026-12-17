#!/usr/bin/env python3
"""Checks that the repository is consistent. Exits 1 and lists what differs.

    python3 scripts/check.py            (needs pycryptodome and geas v0.3.3; no Foundry required)
    python3 scripts/check.py --write    writes the generated files instead of comparing them
    python3 scripts/check.py --built    records the Lean sources as built: run it after `lake build` succeeds

- the message context is the same in formal/Scheme/Spec.lean, evm/xmss.py and scripts/scheme.py;
- the generated files are what their generators give now: the EVM geas sources, assembled bytecodes, manifest,
  Solidity interface/library/deployer, tests (evm/gen.py) and formal/StatementsCheck.lean (below, from the cost model);
- evm/gas.json hashes, tool config, scheme metadata, linear gas model, DP worst-case bound, witness digits, all
  accepted vector predictions/zero-byte counts, and empirical sample/rejected summary invariants are consistent;
- README.md and evm/README.md bytecode, selector, and gas figures match evm/bytecode/leanxmss.json and evm/gas.json;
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
context = re.search(
    r'^def CONTEXT : Bytes := "([^"]*)"\.toUTF8\.toList(?: \+\+ List\.replicate (\d+) 0)?$',
    read("formal", "Scheme", "Spec.lean"), re.M,
)
spec_context = (context.group(1).encode() + bytes(int(context.group(2) or 0))) if context else None
check(spec_context is not None and gen.xmss.CONTEXT == spec_context
      and gen.xmss.FRAME == bytes([0, len(gen.xmss.CONTEXT)]) + gen.xmss.CONTEXT and len(gen.xmss.FRAME) == S.FRAME,
      "the context of formal/Scheme/Spec.lean, evm/xmss.py and scripts/scheme.py differ")

# ---------------------------------------------------------------- the generated files

# formal/StatementsCheck.lean is scripts/StatementsCheck.lean.in with the model's figures in place of its @NAME@.
parameters = dict(N=S.N, V=S.CHAINS, W=S.CHAIN_LENGTH, T=S.TARGET_SUM, H=S.H, CACHED=S.CACHED,
                  MSG_LEN=S.MESSAGE, SIG=S.SIZE, ATTEMPTS=S.ATTEMPTS)
ctx_text = gen.xmss.CONTEXT.rstrip(b"\x00").decode()
ctx_pad = len(gen.xmss.CONTEXT) - len(ctx_text)
check(gen.xmss.CONTEXT == ctx_text.encode() + bytes(ctx_pad), "CONTEXT has non-trailing NUL bytes")
ctx_expr = f'"{ctx_text}".toUTF8.toList' + (f" ++ List.replicate {ctx_pad} 0" if ctx_pad else "")
figures = {
    "BITS": S.BITS, "KEYGEN": S.keygen(), "VERIFY": S.VERIFY,
    "SIGN_WITHIN": S.sign_within(160),
    "PARAMETERS": "".join(f"example : leanXMSS.Spec.{f} = {v} := rfl\n" for f, v in parameters.items())
    # the message context, and its frame byte by byte (evm/xmss.py's, which the vectors are signed with)
    + f"example : leanXMSS.Spec.CONTEXT = {ctx_expr} := rfl\n"
    + "example : leanXMSS.Spec.FRAME =\n    [%s] := by\n  decide +kernel\n"
    % ", ".join("0x%02x" % b for b in gen.xmss.FRAME),
}
statements = read("scripts", "StatementsCheck.lean.in")
for name, value in figures.items():
    statements = statements.replace("@%s@" % name, str(value))

WARM_CALL_ACCESS = 100
COLD_CALL_SURCHARGE = 2500


def eip150_callsite_gas(warm_gas):
    """Minimum gas immediately before STATICCALL so 63/64 forwarding leaves enough for the worst path."""
    callee = warm_gas - WARM_CALL_ACCESS
    if type(warm_gas) is not int or callee <= 0:
        raise ValueError(f"execution_gas ({warm_gas!r}) must be an integer > {WARM_CALL_ACCESS}")
    forwarded_from = callee + (callee - 1) // 63
    if forwarded_from - forwarded_from // 64 != callee:
        raise ValueError(f"EIP-150 headroom invariant failed for callee gas {callee}")
    warm = WARM_CALL_ACCESS + forwarded_from
    return warm, warm + COLD_CALL_SURCHARGE


def sync_prefixed_lines(text, replacements):
    """Replaces unique prefix-matched lines in `text`; returns (updated_text, missing_prefixes)."""
    lines = text.splitlines(keepends=True)
    missing = []
    for prefix, replacement in replacements:
        hits = [i for i, line in enumerate(lines) if line.startswith(prefix)]
        if len(hits) != 1:
            missing.append((prefix, len(hits)))
        else:
            eol = "\n" if lines[hits[0]].endswith("\n") else ""
            lines[hits[0]] = replacement + eol
    return "".join(lines), missing


def render_readmes(manifest_doc, gas_doc):
    """Derives the expected README.md and evm/README.md text from manifest, gas.json, and scheme.py."""
    runtime_bytes = manifest_doc["byte_length"]
    initcode_bytes = manifest_doc["initcode_byte_length"]
    ctor_bytes = initcode_bytes - runtime_bytes
    evm_ver = manifest_doc["evm_version"]
    selector = manifest_doc["selector"]
    abi_sig = manifest_doc["abi"].rsplit("(", 1)[0]
    unpadded_calldata = gen.SIG_AT + S.SIZE

    warm_gas = gas_doc["execution_gas"]
    callee_gas = warm_gas - WARM_CALL_ACCESS
    cold_gas = warm_gas + COLD_CALL_SURCHARGE
    warm_callsite, cold_callsite = eip150_callsite_gas(warm_gas)
    sample = gas_doc["execution_gas_sample"]
    rej = gas_doc["execution_gas_rejected"]

    def row(prop, val):
        return f"| {prop:<16} | {val:<74} |"

    readme_replacements = [
        ("| Signature        | ", row("Signature", f"{S.SIZE:,} B (4-byte leaf index first)")),
        ("| Keys             | ", row("Keys", f"{2 * S.N} B public key, {S.SEED} B secret seed")),
        ("| Message          | ", row("Message", f"{S.MESSAGE} B")),
        ("| EVM runtime      | ", row("EVM runtime",
                                      f"{runtime_bytes:,} B ({initcode_bytes:,} B initcode, geas `{evm_ver}`, standard Solidity ABI)")),
        ("| EVM execution    | ", row("EVM execution",
                                      f"≤ {warm_gas:,} gas consumed, any input (warm call; +{COLD_CALL_SURCHARGE:,} cold; "
                                      f"≥ {warm_callsite:,} / {cold_callsite:,} with EIP-150 headroom; {S.VERIFY_CALLS} Keccak-256 calls)")),
        ("| EVM calldata     | ", row("EVM calldata", f"{S.CALLDATA:,} B ({unpadded_calldata:,} B unpadded)")),
    ]
    evm_readme_replacements = [
        ("| [bytecode/leanxmss.hex](bytecode/leanxmss.hex) | ",
         f"| [bytecode/leanxmss.hex](bytecode/leanxmss.hex) | Deployed runtime bytecode (`{runtime_bytes}` bytes, plain hex) |"),
        ("| [bytecode/leanxmss_initcode.hex](bytecode/leanxmss_initcode.hex) | ",
         f"| [bytecode/leanxmss_initcode.hex](bytecode/leanxmss_initcode.hex) | Creation bytecode (`{initcode_bytes}` bytes = "
         f"{ctor_bytes}-byte constructor + runtime, for Nick's method / `CREATE` / `CREATE2`) |"),
        ("Selector: ",
         f'Selector: `{selector}` (computed in `asm/main.eas` via `.selector("{abi_sig}")`).'),
        ("[gas.json](gas.json) records ",
         f"[gas.json](gas.json) records the exact worst-case gas over every {S.CHAINS}-digit codeword summing to `{S.TARGET_SUM}` "
         f"(`execution_gas`), fitted with zero residual on {sample['signatures']:,} signatures in Foundry (calibrated warm "
         f"`STATICCALL` gas = callee runtime gas + {WARM_CALL_ACCESS} EIP-2929 warm access; add `+{COLD_CALL_SURCHARGE:,}` for a cold call):"),
        ("- Deployed bytecode: ",
         f"- Deployed bytecode: **{runtime_bytes:,} B** runtime (**{initcode_bytes:,} B** initcode)"),
        ("- Worst-case callee gas consumed (any input): ",
         f"- Worst-case callee gas consumed (any input): **<= {warm_gas:,} gas** warm (`{callee_gas:,}` callee runtime + "
         f"`{WARM_CALL_ACCESS:,}` warm access) / **<= {cold_gas:,} gas** cold (sample {sample['signatures']:,} signatures: "
         f"`{sample['least']:,}..{sample['largest']:,}`, mean `{sample['mean']:,}`; codeword reject at sum {rej['least_digit_sum']}: "
         f"`{rej['at_the_least_digit_sum']:,}`; root mismatch: `{rej['at_the_root']:,}`)"),
        ("- Call-site gas required: ",
         f"- Call-site gas required: the figures above exclude caller-side ABI setup, caller memory expansion, `extcodehash` checks, "
         f"return handling, and [EIP-150](https://eips.ethereum.org/EIPS/eip-150) 63/64 forwarding headroom. With memory already expanded "
         f"and unrestricted `gas()`, the minimum gas needed immediately before `STATICCALL` for the worst path is **{warm_callsite:,}** "
         f"warm (`{cold_callsite:,}` cold)."),
    ]

    rendered = {}
    missing = []
    for rel, repls in (("README.md", readme_replacements), ("evm/README.md", evm_readme_replacements)):
        full = os.path.join(ROOT, rel)
        if not os.path.exists(full):
            missing.append((rel, "<file missing>", 0))
            continue
        updated, misses = sync_prefixed_lines(open(full).read(), repls)
        rendered[rel] = updated
        for prefix, count in misses:
            missing.append((rel, prefix, count))
    return rendered, missing


evm_files, vectors = gen.artifacts_and_vectors()
generated = {"formal/StatementsCheck.lean": statements}     # path: the text its generator gives
generated.update(evm_files)

gas = json.loads(read("evm", "gas.json"))
gen_manifest = json.loads(evm_files["evm/bytecode/leanxmss.json"])
try:
    readme_files, readme_missing = render_readmes(gen_manifest, gas)
except Exception as exc:
    readme_files, readme_missing = {}, []
    if "--write" in sys.argv:
        sys.exit(f"failed to derive README figures: {exc}")
    check(False, f"README derivation error: {exc}")
else:
    if readme_missing:
        msg = "\n".join(f"{rel}: expected 1 line starting with {prefix!r}, found {count}"
                        for rel, prefix, count in readme_missing)
        if "--write" in sys.argv:
            sys.exit(msg)
        for rel, prefix, count in readme_missing:
            check(False, f"{rel}: expected 1 line starting with {prefix!r}, found {count}")
    generated.update(readme_files)

if "--write" in sys.argv:
    for path, text in generated.items():
        full = os.path.join(ROOT, path)
        os.makedirs(os.path.dirname(full), exist_ok=True)
        if not os.path.exists(full) or read(path) != text:
            open(full, "w").write(text)
            print("written:", path)
    sys.exit(0)

for path, text in generated.items():
    now = read(path) if os.path.exists(os.path.join(ROOT, path)) else ""
    if now != text:
        lines = [i + 1 for i, (a, b) in enumerate(zip(now.split("\n"), text.split("\n"))) if a != b]
        where = "from line %d" % lines[0] if lines else "the lengths differ"
        check(False, f"{path} is stale ({where}): `scripts/check.py --write`")

# ---------------------------------------------------------------- evm/gas.json provenance & numerical consistency

manifest = json.loads(read("evm", "bytecode", "leanxmss.json"))
solc_pin, evm_pin = gen.foundry_config()

hash_pins = [
    ("main_eas_sha256", ("asm", "main.eas")),
    ("ctor_eas_sha256", ("asm", "ctor.eas")),
    ("runtime_hex_sha256", ("bytecode", "leanxmss.hex")),
    ("initcode_hex_sha256", ("bytecode", "leanxmss_initcode.hex")),
    ("manifest_sha256", ("bytecode", "leanxmss.json")),
    ("interface_sha256", ("src", "ILeanXmss.sol")),
    ("library_sha256", ("src", "LeanXmss.sol")),
    ("deployer_sha256", ("src", "LeanXmssDeployer.sol")),
    ("test_sha256", ("test", "LeanXmss.t.sol")),
    ("gen_py_sha256", ("gen.py",)),
    ("foundry_toml_sha256", ("foundry.toml",)),
]
check(all(gas.get(key) == gen.file_sha256(*rel) for key, rel in hash_pins),
      "evm/gas.json provenance hashes are stale: `evm/gen.py --measure`")

check(gas.get("verifier") == "LeanXmss"
      and gas.get("geas") == gen.GEAS_VERSION
      and gas.get("solc") == solc_pin
      and gas.get("evm_version") == evm_pin == gen.EVM_VERSION
      and gas.get("n") == S.N
      and gas.get("height") == S.H
      and gas.get("wots") == [S.CHAINS, S.CHAIN_LENGTH, S.TARGET_SUM]
      and gas.get("signature_bytes") == S.SIZE
      and gas.get("calldata_bytes") == S.CALLDATA
      and gas.get("runtime_bytes") == manifest["byte_length"]
      and gas.get("initcode_bytes") == manifest["initcode_byte_length"]
      and gas.get("hash_calls") == S.VERIFY_CALLS
      and gas.get("permutations") == S.VERIFY,
      "evm/gas.json metadata or tool configuration mismatches scheme/manifest/foundry.toml")

try:
    model = gas["execution_gas_model"]
    base = model["base"]
    check(type(base) is int and base > 0, "evm/gas.json model base must be a positive integer")
    cost = gen.expand_digit_costs(model["digit_costs"])
    bound, _ = gen.gas_bound(base, cost)
    min_bound = gen.gas_min_bound(base, cost)
    check(gas.get("execution_gas") == bound and bound > 0,
          f"evm/gas.json execution_gas ({gas.get('execution_gas')}) != DP model bound ({bound})")

    worst_str = model.get("worst_digits", "")
    check(isinstance(worst_str, str) and len(worst_str) == S.CHAINS
          and all(ch in "0123" for ch in worst_str),
          "evm/gas.json worst_digits is malformed")
    if isinstance(worst_str, str) and len(worst_str) == S.CHAINS and all(ch in "0123" for ch in worst_str):
        worst_digits = [int(ch) for ch in worst_str]
        check(sum(worst_digits) == S.TARGET_SUM and gen.predicted(base, cost, worst_digits) == bound,
              "evm/gas.json worst_digits does not witness execution_gas")

    expected_vec_gas = [
        gen.predicted(base, cost, gen.xmss.digits(pk[:S.N], pk[S.N:], e, m, sig[4:4 + S.N]))
        for _, pk, e, m, sig in vectors
    ]
    expected_vec_zeros = [gen.call(pk, m, sig).count(0) for _, pk, e, m, sig in vectors]
    check(gas.get("execution_gas_of_each_vector") == expected_vec_gas,
          "evm/gas.json execution_gas_of_each_vector disagrees with gas model on accepted vectors")
    check(gas.get("calldata_zero_bytes_of_each_vector") == expected_vec_zeros,
          "evm/gas.json calldata_zero_bytes_of_each_vector disagrees with ABI-encoded vectors")

    sample = gas["execution_gas_sample"]
    check(sample.get("signatures") == gen.GAS_SAMPLE
          and all(type(sample.get(k)) is int for k in ("least", "mean", "largest"))
          and min_bound <= sample["least"] <= sample["mean"] <= sample["largest"] <= bound,
          "evm/gas.json execution_gas_sample is inconsistent with model bounds")

    rej = gas["execution_gas_rejected"]
    check(rej.get("randomizers") == gen.REJECTED_RANDOMIZERS
          and all(type(rej.get(k)) is int for k in ("least_digit_sum", "at_the_least_digit_sum", "at_the_root"))
          and 0 <= rej["least_digit_sum"] < S.TARGET_SUM
          and 0 < rej["at_the_least_digit_sum"] < min_bound
          and min_bound <= rej["at_the_root"] <= bound,
          "evm/gas.json execution_gas_rejected is inconsistent with model bounds")
except Exception as exc:
    check(False, f"evm/gas.json validation error: {exc}")

if errors:
    print("\n".join("DIFFERS: " + e for e in errors))
    sys.exit(1)
print("ok: the generated files are current, evm/gas.json measures this verifier, formal/ is the tree built last")
