#!/usr/bin/env python3
"""Checks that the repository is consistent. Exits 1 and lists what differs.

    python3 scripts/check.py            (needs Go or GEAS for `make -C evm check`, no pip deps)
    python3 scripts/check.py --write    writes formal/StatementsCheck.lean

Checks:
- the message context and tag are the same in formal/Scheme/Spec.lean, evm/xmss.py, and scripts/scheme.py;
- the address types are the same in formal/Scheme/Spec.lean, evm/xmss.py, and scripts/scheme.py;
- formal/StatementsCheck.lean matches scripts/scheme.py;
- formal/comparator.json matches the headline theorems in formal/AxiomsCheck.lean and formal/Challenge.lean;
- formal/lakefile.toml and formal/**/*.lean do not enable debug.skipKernelTC;
- evm/xmss.py, evm/asm/main.eas, and evm/src/LeanXmss.sol parameters match scripts/scheme.py;
- evm/xmss.py matches the keygen (b = 0) KAT in formal/Tests/Spec.lean and verifies the KAT in evm/test/LeanXmss.t.sol;
- `make -C evm check` passes (geas formatting, zero stack-comment warnings, bytecode/*.hex match asm/*.eas);
- evm/src/LeanXmss.sol (RUNTIME_CODEHASH) matches evm/bytecode/leanxmss.hex.

Does not run `lake build` or `forge test`.
"""

import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
EVM = os.path.join(ROOT, "evm")
sys.path[:0] = [HERE, EVM]
import scheme as S
import xmss

errors = []


def check(ok, what):
    if not ok:
        errors.append(what)


def read(*path):
    return open(os.path.join(ROOT, *path)).read()


# ---------------------------------------------------------------- the message context, tag and address types

spec_lean = read("formal", "Scheme", "Spec.lean")

context = re.search(
    r'^def CONTEXT : Bytes := "([^"]*)"\.toUTF8\.toList(?: \+\+ List\.replicate (\d+) 0)?$',
    spec_lean, re.M,
)
spec_context = (context.group(1).encode() + bytes(int(context.group(2) or 0))) if context else None
check(spec_context is not None and xmss.CONTEXT == spec_context
      and xmss.FRAME == bytes([0, len(xmss.CONTEXT)]) + xmss.CONTEXT and len(xmss.FRAME) == S.FRAME,
      "the context of formal/Scheme/Spec.lean, evm/xmss.py and scripts/scheme.py differ")

tags = re.findall(r'^def TAG : Bytes := "([^"]*)"\.toUTF8\.toList$', spec_lean, re.M)
spec_tag = tags[0].encode() if len(tags) == 1 else None
xmss_tag = getattr(xmss, "TAG", None)
check(spec_tag == S.KEY_TAG and type(xmss_tag) is bytes and xmss_tag == S.KEY_TAG and len(xmss_tag) == S.TAG,
      f"TAG differs (scheme={S.KEY_TAG!r}, Spec.lean={spec_tag!r}, evm/xmss.py={xmss_tag!r})")

expected_adrs_types = {"CHAIN", "WOTS_PK", "TREE", "WOTS_PRF", "SURROGATE", "KEYS"}
check(set(S.ADRS_TYPES) == expected_adrs_types,
      f"scripts/scheme.py ADRS_TYPES keys ({sorted(S.ADRS_TYPES)}) do not match {sorted(expected_adrs_types)}")
for name, want in S.ADRS_TYPES.items():
    matches = re.findall(rf"^def {name} : ℕ := (\d+)$", spec_lean, re.M)
    spec_value = int(matches[0]) if len(matches) == 1 else None
    xmss_value = getattr(xmss, name, None)
    check(type(want) is int and spec_value == want and type(xmss_value) is int and xmss_value == want,
          f"address type {name} differs (scheme={want!r}, Spec.lean={spec_value!r}, evm/xmss.py={xmss_value!r})")

# ---------------------------------------------------------------- formal/StatementsCheck.lean

parameters = dict(N=S.N, V=S.CHAINS, W=S.CHAIN_LENGTH, T=S.TARGET_SUM, H=S.H, CACHED=S.CACHED,
                  MSG_LEN=S.MESSAGE, SIG=S.SIZE, ATTEMPTS=S.ATTEMPTS)
tag_expr = f'"{S.KEY_TAG.decode("ascii")}".toUTF8.toList'
ctx_text = xmss.CONTEXT.rstrip(b"\x00").decode()
ctx_pad = len(xmss.CONTEXT) - len(ctx_text)
check(xmss.CONTEXT == ctx_text.encode() + bytes(ctx_pad), "CONTEXT has non-trailing NUL bytes")
ctx_expr = f'"{ctx_text}".toUTF8.toList' + (f" ++ List.replicate {ctx_pad} 0" if ctx_pad else "")
figures = {
    "BITS": S.BITS, "H1": S.H + 1,
    "KEYGEN": S.KEYGEN_FORMULA, "VERIFY": S.VERIFY,
    "SIGN_WITHIN": S.sign_within(160),
    "PARAMETERS": "".join(f"example : leanXMSS.Spec.{f} = {v} := rfl\n" for f, v in parameters.items())
    + f"example : leanXMSS.Spec.TAG = {tag_expr} := rfl\n"
    + f"example : leanXMSS.Spec.CONTEXT = {ctx_expr} := rfl\n"
    + "example : leanXMSS.Spec.FRAME =\n    [%s] := by\n  decide +kernel\n"
    % ", ".join("0x%02x" % b for b in xmss.FRAME)
    + "".join(f"example : leanXMSS.Spec.{name} = {val} := rfl\n" for name, val in S.ADRS_TYPES.items()),
}
statements = read("scripts", "StatementsCheck.lean.in")
for name, value in figures.items():
    statements = statements.replace("@%s@" % name, str(value))

if "--write" in sys.argv:
    full = os.path.join(ROOT, "formal", "StatementsCheck.lean")
    if not os.path.exists(full) or read("formal", "StatementsCheck.lean") != statements:
        open(full, "w").write(statements)
        print("written: formal/StatementsCheck.lean")
    sys.exit(0)

now = read("formal", "StatementsCheck.lean") if os.path.exists(os.path.join(ROOT, "formal", "StatementsCheck.lean")) else ""
if now != statements:
    check(False, "formal/StatementsCheck.lean is stale: run `python3 scripts/check.py --write`")

# ---------------------------------------------------------------- formal/comparator.json & Challenge.lean

comp_cfg = json.loads(read("formal", "comparator.json"))
comp_theorems = comp_cfg.get("theorem_names", [])
axioms_src = read("formal", "AxiomsCheck.lean")
headline_theorems = re.findall(r"^#print axioms (leanXMSS\.[A-Za-z0-9_]+)\s*$", axioms_src, re.M)
check(comp_theorems == headline_theorems,
      f"formal/comparator.json theorem_names ({comp_theorems}) do not match headline theorems in formal/AxiomsCheck.lean ({headline_theorems})")
challenge_src = read("formal", "Challenge.lean")
for thm in comp_theorems:
    short = thm.removeprefix("leanXMSS.")
    check(re.search(rf"^theorem\s+{re.escape(short)}\b", challenge_src, re.M) is not None,
          f"formal/Challenge.lean is missing `theorem {short}` from formal/comparator.json")

# Check that debug.skipKernelTC is not enabled in formal/lakefile.toml or any Lean source file.
check("skipKernelTC" not in read("formal", "lakefile.toml"),
      "formal/lakefile.toml mentions skipKernelTC")
for dirpath, dirnames, filenames in os.walk(os.path.join(ROOT, "formal")):
    dirnames[:] = [d for d in dirnames if d != ".lake"]
    for fn in filenames:
        if not fn.endswith(".lean"):
            continue
        rel = os.path.relpath(os.path.join(dirpath, fn), ROOT)
        src = open(os.path.join(dirpath, fn)).read()
        if rel in ("formal/StatementsCheck.lean", "formal/leanXMSS.lean"):
            check(re.search(r"set_option\s+debug\.skipKernelTC\b", src) is None,
                  f"{rel} sets debug.skipKernelTC")
        else:
            check("skipKernelTC" not in src, f"{rel} mentions skipKernelTC")

# ---------------------------------------------------------------- evm/ parameters, KAT, assembly, bytecode & wrapper

check(xmss.N == S.N
      and xmss.H == S.H
      and (xmss.V, xmss.W, xmss.T) == (S.CHAINS, S.CHAIN_LENGTH, S.TARGET_SUM)
      and xmss.MSG_LEN == S.MESSAGE
      and xmss.SIG == S.SIZE
      and xmss.ATTEMPTS == S.ATTEMPTS
      and len(xmss.FRAME) == S.FRAME
      and len(xmss.adrs(0)) == S.ADRS,
      "evm/xmss.py parameters do not match scripts/scheme.py")

asm_src = read("evm", "asm", "main.eas")
check(S.ADRS_TYPES.get("CHAIN") == 0,
      f"evm/asm/main.eas assumes implicit TYP_CHAIN = 0, but scripts/scheme.py has {S.ADRS_TYPES.get('CHAIN')!r}")
asm_expected = {
    "N": str(S.N),
    "ADRS_BYTES": str(S.ADRS),
    "H": str(S.H),
    "WOTS_V": str(S.CHAINS),
    "WOTS_TARGET_SUM": str(S.TARGET_SUM),
    "MSG_BYTES": str(S.MESSAGE),
    "TYP_WOTS_PK": f"{S.ADRS_TYPES.get('WOTS_PK')} << 16",
    "TYP_TREE": f"{S.ADRS_TYPES.get('TREE')} << 16",
    "FRAME_WORD": "0x" + xmss.FRAME.hex() + "00" * (32 - len(xmss.FRAME)),
}
for name, want in asm_expected.items():
    m = re.search(rf"^#define\s+{name}\s*=\s*([^;\n]+?)\s*(?:;.*)?$", asm_src, re.M)
    check(m is not None and m.group(1).strip().lower() == want.lower(),
          f"evm/asm/main.eas #define {name} does not match {want}")

spec_tests = read("formal", "Tests", "Spec.lean")
m_seed = re.search(r"^def seed : Bytes := \(ramp (\d+)\)\.map \(· \+ 0x([0-9a-fA-F]+)\)$", spec_tests, re.M)
m_keygen = re.search(
    r'#guard \(run \(keygen seed 0\)\)\.1 =\s*hex "([0-9a-fA-F]+)"',
    spec_tests,
)
check(m_seed is not None and int(m_seed.group(1)) == S.SEED and m_keygen is not None,
      "could not locate keygen seed 0 KAT in formal/Tests/Spec.lean")
if m_seed is not None and int(m_seed.group(1)) == S.SEED and m_keygen is not None:
    base = int(m_seed.group(2), 16)
    kat_seed = bytes((base + i) & 0xff for i in range(S.SEED))
    expected_pk = bytes.fromhex(m_keygen.group(1))
    try:
        actual_pk = xmss.keygen_range(kat_seed, 0, 0)[0]
    except Exception as exc:
        check(False, f"evm/xmss.py keygen_range(seed, 0, 0) raised {type(exc).__name__}: {exc}")
    else:
        check(actual_pk == expected_pk,
              "evm/xmss.py keygen_range(seed, 0, 0) does not match formal/Tests/Spec.lean")

test_src = read("evm", "test", "LeanXmss.t.sol")
m_kat = re.search(
    r'function pythonKey0_0\(\).*?pk = hex"([0-9a-fA-F]+)";\s*message = hex"([0-9a-fA-F]+)";\s*sig = hex"([0-9a-fA-F]+)";',
    test_src,
    re.S,
)
check(m_kat is not None, "could not locate pythonKey0_0() KAT in evm/test/LeanXmss.t.sol")
if m_kat is not None:
    kat_pk, kat_msg, kat_sig = (bytes.fromhex(g) for g in m_kat.groups())
    check(xmss.verify(kat_pk, kat_msg, kat_sig),
          "evm/xmss.py rejected pythonKey0_0() KAT from evm/test/LeanXmss.t.sol")
    check(not xmss.verify(kat_pk, kat_msg, kat_sig[:-1] + bytes([kat_sig[-1] ^ 1])),
          "evm/xmss.py accepted tampered pythonKey0_0() KAT")

make_check = subprocess.run(["make", "-C", EVM, "check"], capture_output=True, text=True)
check(make_check.returncode == 0, f"`make -C evm check` failed:\n{make_check.stdout}{make_check.stderr}")

runtime = bytes.fromhex(read("evm", "bytecode", "leanxmss.hex"))
runtime_codehash = "0x" + xmss.keccak256(runtime).hex()
lib_src = read("evm", "src", "LeanXmss.sol")
for name, want in [("PUBLIC_KEY_BYTES", S.PUBLIC_KEY), ("MESSAGE_BYTES", S.MESSAGE), ("SIGNATURE_BYTES", S.SIZE)]:
    m = re.search(rf"\b{name}\s*=\s*(\d+)\s*;", lib_src)
    check(m is not None and int(m.group(1)) == want,
          f"evm/src/LeanXmss.sol {name} does not match {want}")
m_hash = re.search(r"RUNTIME_CODEHASH\s*=\s*(0x[0-9a-fA-F]{64})\s*;", lib_src)
check(m_hash is not None and m_hash.group(1).lower() == runtime_codehash,
      f"evm/src/LeanXmss.sol RUNTIME_CODEHASH does not match evm/bytecode/leanxmss.hex ({runtime_codehash})")

if errors:
    print("\n".join("DIFFERS: " + e for e in errors))
    sys.exit(1)
print("ok: evm/ parameters, key derivation constants, bytecode and wrapper match, and formal/StatementsCheck.lean matches scripts/scheme.py")
