# Introduction

> **The Lean specification is normative.** The scheme is defined by
> [`formal/Scheme/Spec.lean`](https://github.com/ethereum/lean-xmss/blob/main/formal/Scheme/Spec.lean).
> Where this book and the Lean file disagree, the Lean file is right.



In the proof-of-stake consensus of
Ethereum, validators vote on blocks by signing, and the protocol counts these votes: a block is
finalized when two thirds of the stake have voted for it, and a validator with two conflicting votes
is punished. This setting motivates the use of synchronized signatures, where each signature is tied to a specific timeslot.

This document describes   leanXMSS, a synchronized signature scheme whose security relies entirely on the security of hash functions (concretely, the family of hash functions employing the Keccak permutation, which also underlies Ethereum's hash functions and the SHA-3 standard). LeanXMSS has two important properties:
* the lifetime is limited to $L=2^{b}$ timeslots per key, where $b\le 32$ is chosen at key generation.
* for each timeslot there must be at most one valid signature produced.

## LeanXMSS API

The LeanXMSS API provides the following functions:
- `KeyGen`: Generates a new secret-public key pair from a seed, for a chosen number of timeslots.
- `sign`: Produces a signature for a given message and timeslot.
- `verify`: Verifies a signature against a message. The timeslot is read from the signature.

### Key Generation

$\mathsf{KeyGen}(S,b)$
- **Input:** seed $S$, 32 bytes; pruning parameter $b$, $0\le b\le 32$
- **Output:** public key $\mathsf{pk}$ (40 bytes), secret key $\mathsf{SK}$

The `KeyGen` function generates a new public-secret key pair $(\mathsf{pk}, \mathsf{SK})$ from a given seed $S$. The seed $S$ is the sole source of randomness for the entire leanXMSS lifetime, and must be kept secret. The secret key should be kept confidential as well, while the public key is shared with others to verify signatures.

The key can sign at the timeslots $0,\dots,2^b-1$. Key generation computes one one-time key per timeslot, so a smaller $b$ makes it faster; $b=32$ gives the full lifetime of $2^{32}$ timeslots. Signatures have the same size and are verified the same way for every $b$. A seed makes one key: `KeyGen` must never be called twice with the same seed, not even with a different $b$.

### Signing

$\mathsf{Sign}(\mathsf{SK},\mathsf{e},m)$
- **Input:** secret key $\mathsf{SK}$, timeslot $\mathsf{e}<2^b$, message $m$
- **Output:** signature $\sigma$, which starts with the timeslot $\mathsf{e}$

The `sign` function produces a signature $\sigma$ for a given message $m$ and timeslot $\mathsf{e}$ using the secret key $\mathsf{SK}$. Each timeslot must have at most one valid signature. Two or more signatures for the same timeslot are considered conflicting and are not allowed; doing so not only results in penalties for the signer but also undermines the security guarantees of the synchronized signature scheme.

### Verification

$\mathsf{Verify}(\mathsf{pk},m,\sigma)$
- **Input:** public key $\mathsf{pk}$, message $m$, signature $\sigma$
- **Output:** boolean indicating validity

The `verify` function checks whether a given signature $\sigma$ is valid for the message $m$ under the public key $\mathsf{pk}$. It returns `true` if the signature is valid and `false` otherwise. The timeslot $\mathsf{e}$ is not an input: the verifier reads it from the first four bytes of $\sigma$. An application that expects a signature for a particular timeslot must compare that timeslot with the one in the signature. Verification does not enforce one signature per timeslot: that is the signer's obligation.


## Do's and Don'ts

### Do's
- Keep the secret key $\mathsf{SK}$ confidential, particularly the seed $S$, from which all chain starts are derived, and the pseudorandom function key $\mathit{prf}$.
- Ensure that each timeslot $\mathsf{e}$ has at most one valid signature.
- Use a secure source of randomness for the seed $S$ during key generation.
- Generate every key from its own fresh seed.
- Store the seed $S$ securely for the whole lifetime of the key: it is part of $\mathsf{SK}$, and every signature derives its chain starts from it.
- Keep the public key $\mathsf{pk}$ available for verification purposes.

### Don'ts
- Do not reuse the same timeslot $\mathsf{e}$ for multiple signatures.
- Do not share the secret key $\mathsf{SK}$ with others.
- Do not call `KeyGen` twice with the same seed $S$, not even with a different $b$.