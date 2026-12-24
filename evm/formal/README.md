# Lean4 proof of the EVM verifier

This folder proves that the runtime bytecode of [`bytecode/leanxmss.hex`](../bytecode/leanxmss.hex) answers exactly
what `Spec.verify` of [`formal/Scheme/Spec.lean`](../../formal/Scheme/Spec.lean) accepts, and that the initcode of
[`bytecode/leanxmss_initcode.hex`](../bytecode/leanxmss_initcode.hex) returns that bytecode as the code to deploy. The
proof is about the 780 runtime bytes and the 798 initcode bytes that geas v0.3.3 assembles from [`asm/`](../asm), so
geas is not trusted.

The result rests on:

- the Lean kernel, which checks every proof;
- the EVM semantics and the program logic of [EthLib](https://github.com/ethereum/EthLib);
- the specification of the scheme in [`formal/`](../../formal): `Spec.verify`, the oracles answered by Keccak-f[1600]
  in [`Scheme/Run.lean`](../../formal/Scheme/Run.lean), and its Keccak-256.

To review the proof, read the following files:

| File | Content |
|---|---|
| [`LeanXmssFv/Main.lean`](LeanXmssFv/Main.lean) | The main theorem `answers`, the answer it promises and the gas bound. |
| [`LeanXmssFv/Spec.lean`](LeanXmssFv/Spec.lean) | The ABI encoding of `verify(bytes,bytes,bytes)`, how the code decodes a call, and what the scheme accepts. |
| [`LeanXmssFv/Calls.lean`](LeanXmssFv/Calls.lean) | The decoder against the ABI encoder, and the result for a whole message call and for callers. |
| [`LeanXmssFv/Constructor.lean`](LeanXmssFv/Constructor.lean) | What the initcode returns. |

Reviewing these files and `Spec.verify` shows what the bytecode does. The other files are the proof.
[`Checks/Statements.lean`](Checks/Statements.lean) pins the statements and their definitions, so an edit to any of
them fails the build; `tools/generate-code.py --check` pins the code literals in CI.

## Theorems

- `answers` (`LeanXmssFv/Main.lean`): from Shanghai on (at Glamsterdam, with the rules EthLib holds), with calldata
  shorter than `2^64` bytes and at least 19,847 gas, a call stops and returns the ABI word 1 when it carries no
  value, its calldata decodes and the scheme accepts the signature; it returns 0 for every other call that decodes
  and carries no value, and reverts with no output otherwise. In every case the call leaves the state exactly as it
  found it, keeps the substate (so it writes no log), and has at least its gas less 19,847 left. The caller, the
  value, the calldata and the static flag are left free, so the result holds whichever kind of call reaches the code.
- `decode_eq_some` (`LeanXmssFv/Calls.lean`): calldata decodes to a key, a message and a signature exactly when the
  key and the message have 40 bytes, the signature 2,264, and the calldata is their ABI encoding `abiEncode`, which
  `LeanXmssFv/Spec.lean` writes from the Solidity ABI specification. So `abi.encodeCall(verify, (pk, m, sig))` decodes
  to `(pk, m, sig)`, and nothing else gets through.
- `processMessage_answers` (`LeanXmssFv/Calls.lean`): a whole message call of the code, with no value, no precompile
  and enough gas, ends with the frame of `answers`, rolled back on a revert, under EthLib's single gas counter.
- `meets_answers` (`LeanXmssFv/Calls.lean`): the interpreter meets the callee assumption that EthLib's call rules take,
  such as its rule for a `STATICCALL` to a callee that returns a word.
- `supportedCode_CODE` and `meets_answers_meter` (`LeanXmssFv/Calls.lean`): the code passes the check of the state gas
  meter of EIP-8037, so the callee assumption also holds under that meter, from Glamsterdam.
- `answers_of_runFrame` (`LeanXmssFv/Calls.lean`): with any gas, a run that ends with no error answers as `answers`
  says.
- `initcode_returns_code` and `initcode_reverts_of_value` (`LeanXmssFv/Constructor.lean`): run with no value, the
  initcode returns exactly the runtime bytecode, for 182 gas; with value, it reverts with no output, for 20 gas. Both
  keep the state and the substate.
- `keccak256_eq` (`LeanXmssFv/Keccak.lean`): EthLib's Keccak-256, which the `KECCAK256` opcode uses, and the
  Keccak-256 of `formal/` give the same 32 bytes on every input.

`decode` (`LeanXmssFv/Spec.lean`) states the checks that the code makes on the calldata: exactly 2,596 bytes, the
selector `0xde8f50a1`, the offsets `0x60`, `0xc0` and `0x120`, the lengths 40, 40 and 2,264, and zero padding after
each argument. The scheme is checked on the key, the message and the signature as they stand in the calldata.

The bound on the size of the calldata is the one hypothesis on the call besides the gas: the code compares the size
with 2,596 as a word, so the bound rules out a size that wraps around `2^256`. No chain can pay for such calldata.

## Gas

The bound of 19,847 gas is a proved upper bound on the gas of the verifier's code: 184 gas for the checks of the
calldata and 19,663 for the body. Every part of the code costs the same on every path that reaches it, except the 80
chains; digits that do not sum to 160 return 0 before the chains, and the chains of digits that sum to 160 cost at most
11,080 gas, the cost of forty digits 1 and forty digits 3, which reach that bound of the chains.

The [EVM README](../README.md) measures about 19.8k gas (19,799 to 19,845) on the test vectors. That figure also
counts the 100 gas of the warm `STATICCALL` and the overhead of the Foundry test around the call, and the digits of
the test vectors cost less than the worst case. `LeanXmssFv/Main.lean` also checks that 20,262 gas before a warm call,
and 22,762 before a cold one at Pectra, are the least amounts that forward the bound under EIP-150.

`answers` uses EthLib's single gas counter. The state gas meter of EIP-8037 is covered through `meets_answers_meter`.

## Check

```sh
python3 tools/generate-code.py --check   # LeanXmssFv/Code.lean and Layout.lean match bytecode/
lake exe cache get                       # Mathlib's prebuilt files
lake build --wfail LeanXmssFv Checks     # every proof and every check
```

`tools/generate-code.py` writes `LeanXmssFv/Code.lean` from `bytecode/leanxmss.hex` and
`bytecode/leanxmss_initcode.hex`, and `LeanXmssFv/Layout.lean`, the positions of the labels and macros of
`asm/main.eas` and `asm/ctor.eas` that the proofs name. It derives the positions by walking the assembled bytes along
the expanded source, and fails unless every instruction of the source is the opcode at its position.
`scripts/check.py` checks that geas assembles the hex files from `asm/`.

The build also runs `Checks/`: `Axioms.lean` (the main theorems use only `propext`, `Classical.choice` and
`Quot.sound`), `Statements.lean` (the statements and definitions), and `KnownAnswers.lean` (the decoder and the scheme
on a vector of `test/LeanXmss.t.sol`, valid and tampered).

The proof pins EthLib at `e749ea9bf` and uses the Lean, Mathlib and VCVio versions of `formal/`.
