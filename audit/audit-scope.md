# leanXMSS: Audit Scope

The purpose of the audit is to provide an independent expert assessment of leanXMSS, a stateful
hash-based signature scheme for Ethereum. leanXMSS is a variant of XMSS (RFC 8391 / NIST SP
800-208) using FIPS 205 compressed addresses and message framing. It builds a single Merkle tree
of height 32 (2^32 leaves, optionally pruned to `[0, 2^b)` for `b <= 32`) over WOTS+C one-time keys
(80 chains of length 4, target sum 160). Its hash values are Keccak-256 outputs truncated to 20
bytes, and its keys and secrets are derived with SHAKE256. The scheme is specified in Lean 4
(`formal/Scheme/Spec.lean`), comes with Lean 4 proofs of its security against classical adversaries,
for one user and for up to 2^40 users, and against quantum adversaries in the quantum random
permutation model, and has an on-chain verifier written in Geas EVM assembly (`evm/asm/main.eas`).

The scope covers:

- **the specification:** `formal/Scheme/` (the scheme, Keccak-f[1600], Keccak-256 and SHAKE256);
- **the security model:** `formal/Model/`, including the quantum model in `formal/Model/Quantum/` and
  the external definitions it depends on (VCVio's quantum computations and runtime), as named in the
  module docstrings, together with `formal/SECURITYMODEL.md`, which explains the model;
- **the headline theorems:** `formal/Statements/`: classical strong unforgeability for one user and
  for up to 2^40 users across every pruning `b <= 32` (`Security.lean`), strong unforgeability
  against quantum adversaries for one user and for up to 2^40 users (`QuantumSecurity.lean`),
  correctness, costs, and the equivalence of the lazy and eager random permutation models;
- **the verification harness and tests:** `formal/Challenge.lean` and `formal/comparator.json`
  (verified by `lake comparator`, removing `formal/Proof/` from manual audit scope), together with
  `formal/AxiomsCheck.lean`, `formal/StatementsCheck.lean`, and the known-answer tests in
  `formal/Tests/`;
- **the EVM verifier:** `evm/asm/main.eas`, `evm/asm/ctor.eas`, the assembled bytecode in
  `evm/bytecode/`, and the Solidity wrappers in `evm/src/`;
- **the Python reference:** `evm/xmss.py`, which produces the test vectors that link the Lean
  specification to the EVM verifier.

The audit aims to answer, with evidence, the following questions.

1. Is the signature scheme (its syntax, functionality, properties and limitations) a good fit for
   the intended use, signing on the Ethereum consensus layer? The scheme is stateful: each key is
   pruned to `[0, 2^b)` for `b <= 32` (at most 2^32 one-time keys, one per leaf index); the
   application must never request two signatures at the same leaf index of a key, and must never
   generate two keys from the same seed (even with different prunings `b`).
2. Is the security game in Lean a correct instantiation of stateful strong unforgeability under
   chosen-message attacks (SUF-CMA)? Are the bounds on the adversary's work defined appropriately?
3. Is the random permutation model (RPM) used in the Lean proofs sound, and is it a common model
   for protocols employing sponge-based hash functions?
4. What evidence justifies instantiating the random permutation with Keccak-f[1600], so that SUF-CMA
   carries over to the scheme over the real permutation?
5. Does the proven security level provide an adequate security margin if the security properties of
   Keccak-f[1600] degrade because of improved attacks?
6. Do the Lean statements prove the claim: SUF-CMA with forgery probability at most q / 2^159 for
   every pruning `b <= 32` without reusing a leaf index? Is the counting mode `{direct, verifier}`
   (q counts the adversary's calls of the permutation and its inverse, and the calls of the final
   verification; key generation and the signer are not charged) an appropriate measure of the
   adversary's work?
7. Does the Lean proof assume anything about the security of the underlying components beyond the
   random permutation model?
8. Does the Lean proof rely on any unproven hypothesis or non-standard axioms, or on any
   certificate or computation outside the Lean kernel? This includes the multi-user and quantum
   theorems, the external definitions their statements depend on, and the `Challenge.lean` /
   `lake comparator` verification setup.
9. Is the EVM verifier a faithful implementation of the verifier of `formal/Scheme/Spec.lean`, with
   Keccak-f[1600] as the permutation? This includes `evm/asm/main.eas`, `evm/asm/ctor.eas`, the
   Solidity wrappers in `evm/src/`, the reference `evm/xmss.py`, and the test vectors shared with
   `formal/Tests/`.

Multi-user security (`Statements/Security.lean`, `unforgeabilityMultiUser`):

10. Is the multi-user game an adequate model of a deployment in which many keys share the same
    Keccak-f[1600]? In the game every user has its own uniformly random seed, all users share one
    permutation and one pruning `b`, the adversary may request signatures from every user (and may
    repeat leaf indices for non-target users) and wins with a fresh forgery for any user for which
    it never requested one leaf index twice, and no user is corrupted (no secret key or seed is
    revealed).
11. Do the Lean statements prove 158 bits of security for every pruning `b <= 32` for up to 2^40
    users? Is the counting mode `{direct, sign, verifier}`, which charges each signing request to
    any user as one unit, an appropriate measure of the adversary's work, and how does this level
    compare with the single-user theorem, which is stated in another counting mode?
12. Is the argument of `SECURITYMODEL.md` that security for users with different prunings `b`
    sharing one permutation follows from security for each pruning alone correct, and under which
    counting modes?

Quantum security (`Statements/QuantumSecurity.lean`):

13. Is the quantum random permutation model (QRPM) of `Model/Quantum/` sound, and is it a common
    model for quantum adversaries against sponge-based constructions? Does the meaning of the
    quantum game depend correctly on the external definitions (VCVio) it uses?
14. Is the quantum SUF-CMA game a correct quantum counterpart of the classical stateful game:
    leaf-index non-reuse for the forged user, the freshness of the forgery, how the adversary's
    classical output is obtained, and what is counted and charged? Is counting rounds and parallel
    slots, rather than quantum gates and memory, an appropriate measure of a quantum adversary's
    work? In the multi-user mode the signing requests to all users share the budget `q` with the
    quantum rounds: does the statement cover a realistic number of signatures, for example 2^40
    users signing over their key lifetimes?
15. Do the Lean statements prove the claimed bounds (for the full tree `b = 32`, for one user and
    for up to 2^40 users), and what security level do they give? How do the bounds compare with the
    best known quantum attacks (Grover search over 160-bit values, with and without many targets,
    at a given depth) and with the levels a quantum-resistant scheme for Ethereum should reach?
16. Do the evidence and the margin asked for in questions 4 and 5 hold for quantum adversaries: is
    there quantum cryptanalysis of Keccak-f[1600], or a structural property of the permutation, that
    the quantum random permutation model does not capture?

The audit does not answer the following questions:

1. Properties beyond strong unforgeability, such as the BUFF properties (exclusive ownership,
   message-bound and non-resignability), which the scheme does not claim (`SECURITYMODEL.md`).
2. The derivation of key-generation seeds in wallets, for example from a BIP-39 recovery phrase.
