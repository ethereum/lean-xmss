The standalone EVM verifier of leanXMSS is written in [geas](https://github.com/fjl/geas)
(`#pragma target "shanghai"`, requiring only `PUSH0` / EIP-3855) and assembled with pinned `geas v0.3.3` (with stack checking and
`geas -f -check` enforced). Building and testing follow the same `Makefile` + `forge test`
workflow as [ethereum/sys-asm](https://github.com/ethereum/sys-asm):

```sh
make build                   # format-check and assemble asm/*.eas -> bytecode/*.hex (auto-installs geas v0.3.3 via Go)
make check                   # verify asm/*.eas formatting, zero stack-comment warnings, and bytecode match
make test                    # run make check + forge test
make fmt                     # format asm/*.eas with geas -f -w
forge test                   # run Foundry tests directly (ABI, constructor, library, and vectors)
```

Pass `GEAS=geas` if pinned `geas v0.3.3` is already on your `PATH`.

## Artifacts

| File | Purpose |
| --- | --- |
| [asm/main.eas](asm/main.eas) | Standalone verifier runtime (`.selector(...)` Solidity ABI) |
| [asm/ctor.eas](asm/ctor.eas) | Minimal 18-byte non-payable constructor (`#bytes code: .assemble("main.eas")`) |
| [bytecode/leanxmss.hex](bytecode/leanxmss.hex) | Deployed runtime bytecode (`908` bytes, plain hex) |
| [bytecode/leanxmss_initcode.hex](bytecode/leanxmss_initcode.hex) | Creation bytecode (`926` bytes = constructor + runtime, for `CREATE` / `CREATE2`) |
| [src/ILeanXmss.sol](src/ILeanXmss.sol) | Pure external Solidity interface (`STATICCALL`) matching `bytecode/leanxmss.hex` |
| [src/LeanXmss.sol](src/LeanXmss.sol) | Constants and codehash validation helpers pinning `RUNTIME_CODEHASH` (`isValidVerifier`, `requireValidVerifier`) |
| [test/LeanXmss.t.sol](test/LeanXmss.t.sol) | Core Foundry suite testing KAT vectors, bit flips, ABI edge cases, constructor/`CREATE2`, library helpers, and digit summation |
| [test/LeanXmssVectors.t.sol](test/LeanXmssVectors.t.sol) | Replays all 333 Lean-verified `vectors/verify/corpus.bin` records through `CallRecorder` and `ILeanXmss` with per-suite count and 320-chain-arm assertions |
| [test/LeanXmssSlices.t.sol](test/LeanXmssSlices.t.sol) | Directly executes verbatim assembled `leanxmss.hex` slices for SWAR digit-sum and 4-lane chain dispatch across all 256 digest bytes |
| [test/LeanXmssWire.t.sol](test/LeanXmssWire.t.sol) | Exhaustive wire/ABI boundaries, dirty padding, `@slow_validate` bounds, non-zero `callvalue`, EIP-150 63/64 gas boundary, and low-gas OOG safety |
| [test/LeanXmssDeployer.t.sol](test/LeanXmssDeployer.t.sol) | Initcode/runtime parity, `CREATE`/`CREATE2` deployment, non-payable constructor check, `LeanXmss` helpers, malformed doubles, and caller memory hygiene |
| [test/LeanXmssFuzz.t.sol](test/LeanXmssFuzz.t.sol) | Stateful Foundry fuzzers (`default`: 256 runs, `deep`: 10,000 runs) plus exhaustive 18,752-bit-flip and 6,328-chunk-swap sweeps |
| [scripts/semantic_mutants.py](scripts/semantic_mutants.py) | 69 instruction-aligned semantic bytecode mutation controls gated on 100% obligation-matched semantic kill rate |

## ABI and `STATICCALL` usage

The standalone contract implements:

```solidity
verify(bytes calldata pk, bytes calldata message, bytes calldata sig) external pure returns (bool)
```

Selector: `0xde8f50a1` (computed in `asm/main.eas` via `.selector("verify(bytes,bytes,bytes)")`).

- `pk` is the 40-byte public key `P || root` (20-byte public seed + 20-byte Merkle root).
- `message` is the 40-byte message.
- `sig` is the 2,264-byte signature `e || R || chain values || siblings`; its first 4 bytes are the leaf index `e`, big-endian.
- Invalid inputs (wrong lengths under valid Solidity ABI — including zero-offset empty arguments — off-sum codeword, or root mismatch) return ABI `false` (32 zero bytes).
- Malformed calldata (non-zero `callvalue`, wrong selector, overflowing/truncated offsets or lengths) reverts, as do non-canonical offsets (`!= (0x60, 0xc0, 0x120)`) or non-zero ABI padding (`0xac..0xc4`, `0x10c..0x124`, `0xa1c..0xa24`) for valid `40 / 40 / 2,264`-byte lengths. Solidity callers (`ILeanXmss.verify`, `abi.encodeCall`) always emit canonical offsets and zero padding; raw forwarders must not pass deduplicated/reordered tails or dirty padding.
- Any `calldatasize >= 2,588` with all-zero padding in bytes `2,588..2,596` is accepted. Although the reference signer is deterministic, multiple distinct signatures can verify for the same `(pk, message)`; callers needing replay protection must bind and consume a domain-separated nonce or action ID inside `message` rather than keying on `sig` or raw calldata.

### Calling from Solidity

Pin the verifier address once at deployment via `LeanXmss.requireValidVerifier`, then call `verifier.verify(pk, message, sig)` directly (or inline `LeanXmss.requireValidVerifier(addr).verify(...)` when the address is variable):

```solidity
// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity ^0.8.20;

import {ILeanXmss} from "./ILeanXmss.sol";
import {LeanXmss} from "./LeanXmss.sol";

contract Consumer {
    ILeanXmss public immutable verifier;

    constructor(address verifierAddr) {
        verifier = LeanXmss.requireValidVerifier(verifierAddr);
    }

    function check(
        bytes calldata pk, bytes calldata message, bytes calldata sig
    ) external view returns (bool) {
        return verifier.verify(pk, message, sig);
    }
}
```
