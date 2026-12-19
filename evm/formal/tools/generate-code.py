#!/usr/bin/env python3
"""Write the bytecode of the verifier, and the code addresses that the proofs use, as Lean."""

import argparse
import hashlib
import re
import sys
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EVM = ROOT.parent
RUNTIME_HEX = EVM / "bytecode/leanxmss.hex"
INITCODE_HEX = EVM / "bytecode/leanxmss_initcode.hex"
MAIN_EAS = EVM / "asm/main.eas"
CTOR_EAS = EVM / "asm/ctor.eas"
CODE_LEAN = ROOT / "LeanXmssFv/Code.lean"
LAYOUT_LEAN = ROOT / "LeanXmssFv/Layout.lean"

# The opcodes of the two sources, by name, with no immediate.
OPCODES = {
    "stop": 0x00,
    "add": 0x01,
    "mul": 0x02,
    "sub": 0x03,
    "div": 0x04,
    "lt": 0x10,
    "gt": 0x11,
    "eq": 0x14,
    "iszero": 0x15,
    "and": 0x16,
    "or": 0x17,
    "xor": 0x18,
    "not": 0x19,
    "byte": 0x1A,
    "shl": 0x1B,
    "shr": 0x1C,
    "keccak256": 0x20,
    "callvalue": 0x34,
    "calldataload": 0x35,
    "calldatasize": 0x36,
    "calldatacopy": 0x37,
    "codecopy": 0x39,
    "pop": 0x50,
    "mload": 0x51,
    "mstore": 0x52,
    "mstore8": 0x53,
    "jump": 0x56,
    "jumpi": 0x57,
    "jumpdest": 0x5B,
    "return": 0xF3,
    "revert": 0xFD,
}
OPCODES.update({f"dup{n}": 0x7F + n for n in range(1, 17)})
OPCODES.update({f"swap{n}": 0x8F + n for n in range(1, 17)})


@dataclass
class Item:
    """One element of an expanded source: a label, an instruction, or the start of a macro."""

    kind: str
    name: str
    # The macro expansions that hold the item, outermost first, as (macro, index of the call).
    path: tuple[tuple[str, int], ...]
    # The label that a `jumpi @label` or `jump @label` targets.
    target: str | None = None


def strip(line: str) -> str:
    """A line of source without its comment."""
    return line.split(";", 1)[0].strip()


def parse(path: Path) -> tuple[list[str], dict[str, list[str]]]:
    """The top-level lines of a geas source, and the bodies of its instruction macros."""
    top: list[str] = []
    macros: dict[str, list[str]] = {}
    lines = path.read_text().splitlines()
    i = 0
    while i < len(lines):
        line = strip(lines[i])
        i += 1
        macro = re.match(r"#define\s+%(\w+)(?:\([^)]*\))?\s*\{$", line)
        if macro:
            body: list[str] = []
            while strip(lines[i]) != "}":
                if strip(lines[i]):
                    body.append(strip(lines[i]))
                i += 1
            i += 1
            macros[macro.group(1)] = body
        elif line and not line.startswith("#define") and not line.startswith("#pragma"):
            top.append(line)
    return top, macros


def expand(
    lines: list[str],
    macros: dict[str, list[str]],
    path: tuple[tuple[str, int], ...] = (),
) -> list[Item]:
    """The items of some lines, with each macro call expanded in place."""
    items: list[Item] = []
    calls: dict[str, int] = {}
    for line in lines:
        call = re.match(r"%(\w+)(?:\(.*\))?$", line)
        label = re.match(r"(\w+):$", line)
        data = re.match(r"#bytes\s+(\w+):", line)
        if call:
            name = call.group(1)
            index = calls.get(name, 0)
            calls[name] = index + 1
            inner = path + ((name, index),)
            items.append(Item("macro", name, inner))
            items.extend(expand(macros[name], macros, inner))
        elif label:
            items.append(Item("label", label.group(1), path))
        elif data:
            items.append(Item("data", data.group(1), path))
        else:
            words = line.split()
            target = (
                words[1][1:] if len(words) > 1 and words[1].startswith("@") else None
            )
            # `jumpi @label` is a push of the label, then the jump.
            if target is not None and words[0] != "push":
                items.append(Item("op", "push", path))
            items.append(Item("op", words[0], path, target))
    return items


def source_map(
    code: bytes, items: list[Item], data_size: int = 0
) -> list[tuple[Item, int]]:
    """Each item with its position in the code, checking each opcode against the source."""
    placed: list[tuple[Item, int]] = []
    pc = 0
    for item in items:
        placed.append((item, pc))
        if item.kind == "macro":
            continue
        if item.kind == "data":
            pc += data_size
            continue
        byte = code[pc]
        if item.kind == "label":
            # geas places a JUMPDEST at each label of code.
            expected = {0x5B}
        elif item.name == "push":
            expected = set(range(0x5F, 0x80))
        else:
            expected = {OPCODES[item.name]}
        if byte not in expected:
            sys.exit(f"the source does not match the bytecode at 0x{pc:x}: {item}")
        pc += 1 + (byte - 0x5F if 0x60 <= byte <= 0x7F else 0)
    if pc != len(code):
        sys.exit(f"the source covers {pc} bytes, but the bytecode has {len(code)}")
    return placed


def jump_dests(code: bytes) -> list[int]:
    """The positions of the JUMPDEST opcodes of the code, outside push data."""
    dests: list[int] = []
    pc = 0
    while pc < len(code):
        if code[pc] == 0x5B:
            dests.append(pc)
        pc += 1 + (code[pc] - 0x5F if 0x60 <= code[pc] <= 0x7F else 0)
    return dests


def hex_bytes(path: Path) -> bytes:
    """The bytes of a hex file."""
    return bytes.fromhex(path.read_text().strip())


CODE_HEADER = """\
module

public import EthLib.Execution.Proofs.Evm.Logic.NatCode

/-!
# The bytecode of the leanXMSS verifier

- The runtime code and the initcode that geas v0.3.3 assembles from `evm/asm/`.
- `evm/formal/tools/generate-code.py` writes this file, and CI checks it against `evm/bytecode/`.
- One big-endian number holds each code, so a fact about a byte costs the same at every position.
-/

@[expose] public section

namespace LeanXmssFv

open EthLib.Execution.Evm.Logic

"""


def render_code(code: bytes, initcode: bytes) -> str:
    """The Lean file of the runtime code and of the initcode."""

    def number(name: str, what: str, data: bytes) -> str:
        return (
            f"/-- {what} as one number, the first byte highest. -/\n"
            f"def {name} : Nat :=\n"
            "  -- One literal on one line, which Lean elaborates at once.\n"
            "  --\n"
            f"  -- Its SHA-256 is `{hashlib.sha256(data).hexdigest()}`.\n"
            f"  0x{data.hex()}\n\n"
        )

    return (
        CODE_HEADER
        + f"/-- The size of the runtime code: {len(code)} bytes. -/\n"
        + f"def CODE_SIZE : Nat := {len(code)}\n\n"
        + number("CODE_NUMBER", "The runtime code", code)
        + "/-- The runtime code of the leanXMSS verifier, as `evm/bytecode/leanxmss.hex`. -/\n"
        + "def CODE : ByteArray := NatCode.ofNat CODE_NUMBER CODE_SIZE\n\n"
        + f"/-- The size of the initcode: {len(initcode)} bytes. -/\n"
        + f"def INITCODE_SIZE : Nat := {len(initcode)}\n\n"
        + number("INITCODE_NUMBER", "The initcode", initcode)
        + "/-- The initcode of the verifier, as `evm/bytecode/leanxmss_initcode.hex`. -/\n"
        + "def INITCODE : ByteArray := NatCode.ofNat INITCODE_NUMBER INITCODE_SIZE\n\n"
        + "end LeanXmssFv\n"
    )


LAYOUT_HEADER = """\
module

/-!
# Where the code is

- The positions in the code of the labels and macros of `evm/asm/main.eas` and `evm/asm/ctor.eas`.
- `evm/formal/tools/generate-code.py` writes this file from the bytecode and the label order.
- The proofs name positions by these constants, so a change of the code moves them here.
-/

@[expose] public section

namespace LeanXmssFv.Layout

"""


def wrap(words: list[str]) -> str:
    """A Lean list of words, wrapped at 100 columns."""
    lines = ["  ["]
    for i, word in enumerate(words):
        piece = word + ("]" if i == len(words) - 1 else ",")
        if len(lines[-1]) + 1 + len(piece) > 100:
            lines.append("    ")
        elif not lines[-1].endswith("["):
            lines[-1] += " "
        lines[-1] += piece
    return "\n".join(lines)


def by_index(name: str, doc: str, values: list[int]) -> str:
    """A function of an index, from a list of positions, and 0 past its end."""
    cases = "".join(f"  | {i} => 0x{v:x}\n" for i, v in enumerate(values))
    return f"/-- {doc} -/\ndef {name} : Nat → Nat\n{cases}  | _ => 0\n\n"


def render_layout(
    main: list[tuple[Item, int]], ctor: list[tuple[Item, int]], dests: list[int]
) -> str:
    """The Lean file of the positions that the proofs use."""

    def find(
        placed: list[tuple[Item, int]],
        kind: str,
        name: str,
        path: tuple[tuple[str, int], ...] = (),
    ) -> int:
        found = [
            pc
            for item, pc in placed
            if item.kind == kind and item.name == name and item.path == path
        ]
        if len(found) != 1:
            sys.exit(f"expected one {kind} {name} at {path}, found {len(found)}")
        return found[0]

    def jumpi(
        placed: list[tuple[Item, int]],
        target: str,
        path: tuple[tuple[str, int], ...] = (),
    ) -> int:
        found = [
            pc
            for item, pc in placed
            if item.kind == "op" and item.target == target and item.path == path
        ]
        if len(found) != 1:
            sys.exit(f"expected one jump to {target} at {path}, found {len(found)}")
        return found[0]

    labels = [pc for item, pc in main if item.kind == "label"]
    if labels != dests:
        sys.exit("the labels of the source are not the JUMPDESTs of the code")
    chain = [("chain", j) for j in range(4)]
    out = LAYOUT_HEADER
    out += "/-- The jump destinations of the runtime code, in order: one for each label. -/\n"
    out += "def DESTS : List Nat :=\n" + wrap([f"0x{d:x}" for d in dests]) + "\n\n"
    out += "/-! ## The labels of the runtime code -/\n\n"
    for name, doc in [
        ("verify", "`verify`: the body, once the calldata passes the checks."),
        ("wots", "`wots`: the setup of the chains, once the digits sum to 160."),
        ("pass", "`pass`: the start of a pass of four chains."),
        ("level", "`level`: the start of a level of the Merkle path."),
    ]:
        out += f"/-- {doc} -/\ndef {name} : Nat := 0x{find(main, 'label', name):x}\n\n"
    for name, doc in [
        ("from1", "`from1` in chain `j` of a pass: the hash from position 1."),
        ("from2", "`from2` in chain `j` of a pass: the hash from position 2."),
        ("end", "`end` in chain `j` of a pass: the store of the end of the chain."),
    ]:
        values = [find(main, "label", name, (c,)) for c in chain]
        out += by_index(f"«{name}»" if name == "end" else name, doc, values)
    out += "/-! ## Other positions of the runtime code -/\n\n"
    out += "/-- The JUMPI of the checks of the calldata, to `verify`. -/\n"
    out += f"def checkJump : Nat := 0x{jumpi(main, 'verify'):x}\n\n"
    out += "/-- The JUMPI of the digit sum, to `wots`. -/\n"
    out += f"def sumJump : Nat := 0x{jumpi(main, 'wots'):x}\n\n"
    out += "/-- The JUMPI back to `pass`. -/\n"
    out += f"def passJump : Nat := 0x{jumpi(main, 'pass'):x}\n\n"
    out += "/-- The JUMPI back to `level`. -/\n"
    out += f"def levelJump : Nat := 0x{jumpi(main, 'level'):x}\n\n"
    ne = [find(main, "macro", "cd_ne_or", (("cd_ne_or", i),)) for i in range(6)]
    nonzero = [
        find(main, "macro", "cd_nonzero_or", (("cd_nonzero_or", i),)) for i in range(3)
    ]
    # After the last check, the first item that is in no macro.
    nonzero.append(
        next(pc for item, pc in main if pc > nonzero[-1] and item.path == ())
    )
    out += by_index(
        "neCheck",
        "Check `i` of a calldata word against its value, and for `i = 6` the next check.",
        ne + nonzero[:1],
    )
    out += by_index(
        "zeroCheck",
        "Check `i` of zero padding, and for `i = 3` the byte after the checks.",
        nonzero,
    )
    returns = [
        find(main, "macro", "return_bool", (("return_bool", i),)) for i in range(2)
    ]
    out += by_index(
        "returnBool",
        "The two returns of a word: 0 on a digit sum other than 160, then the verdict.",
        returns,
    )
    starts = [find(main, "macro", "chain", (c,)) for c in chain]
    # After the four chains, the first item of the pass that is in no macro.
    starts.append(next(pc for item, pc in main if pc > starts[-1] and item.path == ()))
    out += by_index(
        "chainStart",
        "The first byte of chain `j` of a pass, and for `j = 4` the byte after them.",
        starts,
    )
    steps = [
        [find(main, "macro", "step", (c, ("step", k))) for c in chain] for k in range(3)
    ]
    out += (
        "/-- The first byte of the hash from position `k` in chain `j` of a pass. -/\n"
    )
    out += "def stepStart : Nat → Nat → Nat\n"
    for k in range(3):
        for j in range(4):
            out += f"  | {k}, {j} => 0x{steps[k][j]:x}\n"
    out += "  | _, _ => 0\n\n"
    out += "/-! ## The constructor -/\n\n"
    out += "/-- `do_revert` of the constructor: a call with value reverts there. -/\n"
    out += f"def ctorRevert : Nat := 0x{find(ctor, 'label', 'do_revert'):x}\n\n"
    out += "/-- `code` of the constructor: the runtime code starts there, in the initcode. -/\n"
    out += f"def ctorCode : Nat := 0x{find(ctor, 'data', 'code'):x}\n\n"
    out += "end LeanXmssFv.Layout\n"
    return out


def main() -> int:
    """Write the files, or with --check fail if one differs from what would be written."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail if a file is stale")
    args = parser.parse_args()
    code = hex_bytes(RUNTIME_HEX)
    initcode = hex_bytes(INITCODE_HEX)
    # The initcode ends with the runtime code, which its constructor copies out.
    if not initcode.endswith(code):
        print(f"{INITCODE_HEX} does not end with {RUNTIME_HEX}", file=sys.stderr)
        return 1
    main_top, main_macros = parse(MAIN_EAS)
    ctor_top, ctor_macros = parse(CTOR_EAS)
    main_map = source_map(code, expand(main_top, main_macros))
    ctor_map = source_map(initcode, expand(ctor_top, ctor_macros), data_size=len(code))
    outputs = {
        CODE_LEAN: render_code(code, initcode),
        LAYOUT_LEAN: render_layout(main_map, ctor_map, jump_dests(code)),
    }
    stale = False
    for path, text in outputs.items():
        if not args.check:
            path.write_text(text)
        elif not path.exists() or path.read_text() != text:
            print(f"{path} is not generated from {EVM / 'bytecode'}", file=sys.stderr)
            stale = True
    return 1 if stale else 0


if __name__ == "__main__":
    sys.exit(main())
