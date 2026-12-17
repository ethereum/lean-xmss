# leanXMSS: Audit Scope

The purpose of the audit is to provide an independent expert assessment of leanXMSS, a stateful
hash-based signature scheme for Ethereum. leanXMSS is a variant of XMSS (RFC 8391 / NIST SP
800-208) using FIPS 205 compressed addresses and message framing. It builds a single Merkle tree
of height 32 (2^32 leaves) over WOTS+C one-time keys (80 chains of length 4, target sum 160). Its
hash values are Keccak-256 outputs truncated to 20 bytes, and its keys and secrets are derived with
SHAKE256. The scheme is specified in Lean 4 (`formal/Scheme/Spec.lean`), comes with a Lean 4 proof of
its security, and has an on-chain verifier written in Geas EVM assembly (`evm/asm/main.eas`).

The scope covers:

- **the specification:** `formal/Scheme/` (the scheme, Keccak-f[1600], Keccak-256 and SHAKE256);
- **the security model:** `formal/Model/`;
- **the headline theorems:** `formal/Statements/` (security, correctness, costs, and the equivalence
  of the lazy and eager random permutation models);
- **the proofs:** `formal/Proof/`, with `AxiomsCheck.lean`, `StatementsCheck.lean` and the known-answer
  tests in `formal/Tests/`;
- **the EVM verifier:** `evm/asm/main.eas`, `evm/asm/ctor.eas`, the assembled bytecode in
  `evm/bytecode/`, and the Solidity wrappers in `evm/src/`;
- **the Python reference:** `evm/xmss.py`, which produces the test vectors that link the Lean
  specification to the EVM verifier.

The audit aims to answer, with evidence, the following questions.

1. Is the signature scheme (its syntax, functionality, properties and limitations) a good fit for
   the intended use, signing on the Ethereum consensus layer? The scheme is stateful: each key has
   2^32 one-time keys (one per leaf index), and the application must never request two signatures at
   the same leaf index of a key.
2. Is the security game in Lean a correct instantiation of stateful strong unforgeability under
   chosen-message attacks (SUF-CMA)?
3. Is the random permutation model (RPM) used in the Lean proofs sound, and is it a common model
   for protocols employing sponge-based hash functions?
4. What evidence justifies instantiating the random permutation with Keccak-f[1600], so that SUF-CMA
   carries over to the scheme over the real permutation?
5. Does the proven security level provide an adequate security margin if the security properties of
   Keccak-f[1600] degrade because of improved attacks?
6. Do the Lean statements prove the claim: SUF-CMA with forgery probability at most q / 2^159 for
   up to 2^32 signing requests per key without reusing a leaf index? Is the counting mode
   `{direct, verifier}` (q counts the adversary's calls of the permutation and its inverse, and the
   calls of the final verification; key generation and the signer are not charged) an appropriate
   measure of the adversary's work?
7. Does the Lean proof assume anything about the security of the underlying components beyond the
   random permutation model?
8. Does the Lean proof rely on any unproven hypothesis or non-standard axioms, or on any
   certificate or computation outside the Lean kernel?
9. Is the EVM verifier a faithful implementation of the verifier of `formal/Scheme/Spec.lean`, with
   Keccak-f[1600] as the permutation? This includes `evm/asm/main.eas`, `evm/asm/ctor.eas`, the
   Solidity wrappers in `evm/src/`, the reference `evm/xmss.py`, and the test vectors shared with
   `formal/Tests/`.


The audit does not answer the following questions, as these issues will be covered in separate modules:
1. How do multi-key (multi-user) and quantum adversaries affect the security of the scheme?
