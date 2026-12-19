# Scheme

## Parameters

The [Lean specification](https://github.com/ethereum/lean-xmss/blob/a9649307fe945d12f7afed23147a68f681dd03fd/formal/Scheme/Spec.lean#L38-L60) uses **160-bit hash values**.
Each two-bit digit selects one of four positions on a WOTS+C chain, so a
160-bit digest supplies exactly 80 digits.

<a id="def-params"></a>
**Parameters.**

Here are the parameters used in the scheme. In the algorithm descriptions below, their values are **fixed** and inlined to simplify presentation.

| Lean | Symbol | Value | Meaning |
|---|---|---|---|
| `N` | $n$ | $20$ | Bytes per hash value |
| `V` | $v$ | $80$ | WOTS+C chains per one-time key |
| `W` | $w$ | $4$ | Positions per chain, including the start |
| `T` | $T$ | $160$ | Required sum of the 80 digits |
| `H` | $h$ | $32$ | Tree height, giving up to $2^{32}$ one-time keys |
| `CACHED` | $c^{\ast}$ | $10$ | Lowest tree level stored in the secret key (level $b$ if $b<10$) |
| `MSG_LEN` | $\ell _m$ | $40$ | Bytes per message |
| `ATTEMPTS` | $A$ | $2^{32}$ | Maximum randomizer attempts per signature |
| `SIG` | $4+n+vn+hn$ | $2264$ | Bytes per signature |


**Constants.**

The key derivation tag $\mathit{TAG}$ is the eight ASCII bytes of `leanXMSS`.
The message context $\mathit{CONTEXT}$ is 18 bytes: the 15 ASCII bytes of `leanXMSS:160-v1` followed by three zero bytes.
Prefixing the context with a zero byte and its one-byte length (`12` in hexadecimal)
gives the 20-byte frame used in both signing hashes.

$$
\mathit{FRAME}=\texttt{00}\mathbin{\Vert}\texttt{12}\mathbin{\Vert}\mathit{CONTEXT}.
$$

Byte by byte, in hexadecimal:

| Constant | Bytes | Value |
|---|---:|---|
| $\mathit{TAG}$ | 8 | `6c 65 61 6e 58 4d 53 53` |
| $\mathit{CONTEXT}$ | 18 | `6c 65 61 6e 58 4d 53 53 3a 31 36 30 2d 76 31 00 00 00` |
| $\mathit{FRAME}$ | 20 | `00 12 6c 65 61 6e 58 4d 53 53 3a 31 36 30 2d 76 31 00 00 00` |

<a id="def-vars"></a>
**Variables.**

| Lean | Symbol | Size | Meaning |
|---|---|---|---|
| `S` | $S$ | 32 bytes | Uniformly random secret seed |
| `b` | $b$ | $0\le b\le 32$ | Pruning parameter: the key signs at the leaf indices below $2^b$ |
| `P` | $P$ | 20 bytes | Public parameter derived from the seed |
| `prf` | $\mathit{prf}$ | 32 bytes | Secret used to derive the initial randomizer |
| `root` | $\mathit{root}$ | 20 bytes | Merkle root |
| `pk` | $\mathit{pk}$ | 40 bytes | $P\mathbin{\Vert}\mathit{root}$ |
| `R` | $R$ | 20 bytes | Randomizer included in the signature |

### Security bound

The [Lean security theorems](https://github.com/ethereum/lean-xmss/blob/a9649307fe945d12f7afed23147a68f681dd03fd/formal/Statements/Security.lean)
prove **strong unforgeability under chosen-message attack in the random permutation model**,
for many keys and for one. Both hold for every pruning $b\le 32$, with all keys pruned at the same $b$.

With up to $2^{40}$ keys, each generated from its own seed, the scheme has **158 bits** of security (`unforgeabilityMultiUser`). The adversary receives every public key and may ask the owner of any key for signatures on messages and timeslots of its choice. It wins with a signature that verifies under one of the keys and that the owner of this key never returned for that message, provided it never requested two signatures at one timeslot under this key. If the adversary's charged work is bounded by $q\ge 1$, its probability of forgery is at most $q\cdot 2^{-158}$. The work counts the adversary's forward and inverse permutation queries, its signing requests for all keys (one unit each) and the permutation calls made during final verification.

For a single key the bound is **159 bits** (`unforgeability`): the probability of forgery is at most $q\cdot 2^{-159}$, and signing requests are not counted. Neither bound counts the permutation calls of key generation or of the signer. The game and the definition of bits of security are explained in [`SECURITYMODEL.md`](https://github.com/ethereum/lean-xmss/blob/a9649307fe945d12f7afed23147a68f681dd03fd/formal/SECURITYMODEL.md).

The theorems are stated in the random permutation model, where the permutation inside SHAKE and Keccak calls is treated as an a priori unknown to the attacker, uniformly random transformation. The validity of the security bounds with respect to the actual instantiation of SHAKE and Keccak relies on the assumption that their permutation Keccak-f behaves like a random permutation, and may stop holding if a cryptanalytic attack uncovers significant deviations from this behavior.

The theorems assume uniform seeds and the deterministic signer.
**The caller must never sign twice at the same timeslot under one key.**
The caller tracks used indices.
**Every key must come from its own seed**: the theorems say nothing about two keys generated from one seed, not even with different $b$.

## Key Generation



<a id="alg-kg"></a>
**Algorithm 1** $\mathsf{KeyGen}(S,b)$ ([`Spec.keygen`](https://github.com/ethereum/lean-xmss/blob/a9649307fe945d12f7afed23147a68f681dd03fd/formal/Scheme/Spec.lean#L191-L199))

- **Input** — a 32-byte seed $S$ and a pruning parameter $0\le b\le 32$
- **Output** — a 40-byte public key $\mathit{pk}$ and secret key $\mathsf{SK}$

The key signs at the leaf indices $0,\dots,2^b-1$; with $b=32$ it is the whole tree. Key generation computes only these $2^b$ one-time keys and the tree above them. The rest of the tree is replaced by [surrogates](XMSS.md#def-pruned).

The key derivation prefix binds the first and last leaf indices, $0$ and $2^b-1$. Four zero
bytes separate the tag from the first index. Set

$$
B=\mathit{TAG}\mathbin{\Vert}\texttt{00 00 00 00}\mathbin{\Vert}
\mathrm{BE} _4(0)\mathbin{\Vert}\mathrm{BE} _4(2^{b}-1).
$$

In the first two operations we generate public parameter $P$ and the pseudorandom function key $\mathit{prf}$ from the seed $S$.
1. $o\gets\mathrm{SHAKE256}(B\mathbin{\Vert}\mathrm{ADRS}(9)\mathbin{\Vert}S,52)$
2. $P\gets o[0..20)$ and $\mathit{prf}\gets o[20..52)$

<details>
<summary>Secret derivation</summary>

![Key generation, steps 1-2: deriving P and prf](images/keygen-steps-1-2.png)

</details>


Then for each timeslot $e<2^b$ we compute $80$ secret chain starts. Each chain start is then iterated through the non-invertible $\mathsf{chain}$ function to produce 3 more chain elements. The 80 chain ends are then compressed into a single value using the tweakable hash $\mathrm{Th}$ to form the leaf node of the Merkle tree.

3. **for** $e=0,1,\dots,2^{b}-1$ **do**
4. &emsp; $(\mathit{sk} _{e,i}) _{i<80}\gets\mathsf{chunks}\bigl(\mathrm{SHAKE256}(P\mathbin{\Vert}\mathrm{ADRS}(5,e)\mathbin{\Vert}S,1600),20\bigr)$
5. &emsp;**for** $i=0,\dots,79$ **do**
6. &emsp;&emsp; $p _{e,i}\gets\mathsf{chain}(P,e,i,\mathit{sk} _{e,i},0,3)$
7. &emsp; $X _{0,e}\gets\mathrm{Th}(P,\mathrm{ADRS}(1,e),p _{e,0}\mathbin{\Vert}\cdots\mathbin{\Vert}p _{e,79})$

<details>
<summary>Chain construction</summary>

![Key generation, steps 3-7: chain construction](images/keygen-steps-3-7.png)

</details>

All leaf nodes $X _{0,e}$ are then used to build the Merkle tree above them, up to the node $X _{b,0}$.

8. **for** $z=1,\dots,b$ **do**
9. &emsp;**for** $j=0,\dots,2^{b-z}-1$ **do**
10. &emsp;&emsp; $X _{z,j}\gets\mathrm{Th}(P,\mathrm{ADRS}(2,0,z,j),X _{z-1,2j}\mathbin{\Vert} X _{z-1,2j+1})$

From height $b$ up to the root, the key holds only the leftmost node $X _{z,0}$ of each level. Its sibling $X _{z,1}$ would be the root of the subtree above the leaves $2^z,\dots,2^{z+1}-1$, which a pruned key does not have. It is replaced by a [surrogate](XMSS.md#def-pruned), a 20-byte value derived from the seed. With $b=32$ the loop below is empty and $X _{32,0}$ is already the root.

11. **for** $z=b,\dots,31$ **do**
12. &emsp; $X _{z,1}\gets\mathrm{SHAKE256}(P\mathbin{\Vert}\mathrm{ADRS}(8,0,z,1)\mathbin{\Vert}S,20)$
13. &emsp; $X _{z+1,0}\gets\mathrm{Th}(P,\mathrm{ADRS}(2,0,z+1,0),X _{z,0}\mathbin{\Vert} X _{z,1})$
14. $\mathit{root}\gets X _{32,0}$

<details>
<summary>Tree construction</summary>

![Key generation: tree construction, shown for the whole tree](images/keygen-steps-8-11.png)

The figure shows the whole tree, $b=32$, where steps 11–13 do nothing.

</details>

Top level nodes of the Merkle tree are stored in the secret key for efficient signing.

15. **return** $\mathit{pk}=P\mathbin{\Vert}\mathit{root}$ and $\mathsf{SK}=\bigl(S,P,\mathit{prf},\mathit{root},b,\mathit{upper}\bigr)$, where $\mathit{upper}$ holds the levels $\min(10,b)$ to $32$: level $z$ is $(X _{z,j}) _{j<2^{b-z}}$ for $z < b$, the pair $(X _{z,0},X _{z,1})$ for $b\le z\le 31$, and $(\mathit{root})$ for $z=32$

## Signing

The caller supplies an unused timeslot $e<2^b$. The signer selects a randomizer and hashes the message with it to obtain a set of 80 2-bit [digits](preliminaries.md#def-digits). It repeats with successive
randomizers until the  digits sum to $160$ as integers.
It then reveals each [chain](XMSS.md#def-chain) at the position specified by its digit.

The value 160 is called the **target sum**. There are $|\mathcal{V}|\approx 2^{143.6}$ strings of 80 digits that sum to 160, so a random digest hits one with probability $|\mathcal{V}|/2^{160}\approx 2^{-16.36}$, and the signer needs about 84,352 trials on average. Since 160 is above the average sum of 120, the verifier completes only $80\cdot 3-160=80$ chain steps. That the target sum equals the digest length in bits is a coincidence; the security level is 159 bits for one key.

<a id="alg-sign"></a>
**Algorithm 2** $\mathsf{Sign}(\mathsf{SK},e,m)$ ([`Spec.randomizer`, `Spec.path` and `Spec.sign`](https://github.com/ethereum/lean-xmss/blob/a9649307fe945d12f7afed23147a68f681dd03fd/formal/Scheme/Spec.lean#L203-L231))

- **Input** — secret key $\mathsf{SK}$, leaf index $e\in\mathbb{N}$ and message $m$
- **Output** — a 2,264-byte signature $\sigma$ or failure $\bot$

In the first step we reject messages that do not have the expected length or timeslot indices that exceed the allowed range.

1. **if** $|m|\ne40$ or $e\ge2^{b}$ **then return** $\bot$

Then we compute the initial value of the randomizer $R _0$ from the secret key, public parameter,  message, and timeslot. We iterate over successive values of $c$ to derive candidate randomizers $R$ until we find one that hashes into digits summing to the target sum.

2. $R _0\gets\mathrm{BE}^{-1}\bigl(\lfloor \mathrm{Keccak256}(\mathit{prf}\mathbin{\Vert}P\mathbin{\Vert}\mathit{FRAME}\mathbin{\Vert}m\mathbin{\Vert}\mathrm{BE} _{4}(e))\rfloor _{20}\bigr)$
3. **for** $c=0,1,\dots,2^{32}-1$ **do**
4. &emsp; $R\gets\mathrm{BE} _{20}\bigl((R _0+c)\bmod2^{160}\bigr)$
5. &emsp; $x\gets\mathsf{digits}(\mathrm{Keccak256}(R\mathbin{\Vert}P\mathbin{\Vert}\mathit{root}\mathbin{\Vert}\mathit{FRAME}\mathbin{\Vert}m\mathbin{\Vert}\mathrm{BE} _4(e)))$
6. &emsp;**if** $\sum _{i=0}^{79}x _i=160$ **then go to** line 8 with $(R,x)$
7. **return** $\bot$ ▷ *all attempts failed*

In the unlikely event that no suitable randomizer is found after exhausting all values of $c$, the algorithm **returns failure**.
<details>
<summary>Finding a suitable randomizer</summary>

![Randomizer search](images/signing-steps-2-7.png)

</details>


If we reach this point, it means we have found a suitable randomizer $R$ and corresponding digits $x$ that satisfy the target sum condition. We can now proceed with the signature generation using these values. The node values $val _i$ are derived from the chains and form the first part of the signature.

8. Derive $(\mathit{sk} _{e,i}) _{i<80}$ as in [Algorithm 1](#alg-kg), line 4
9. $\mathit{val} _i\gets\mathsf{chain}(P,e,i,\mathit{sk} _{e,i},0,x _i)$ for $0\le i<80$

In order to compute the authentication path for the leaf corresponding to timeslot $e$, we first determine the first leaf index $f$ under the node at height $c$ above $e$, where $c=\min(10,b)$. We then compute the leaves of this subtree and derive the lower part of the Merkle tree up to height $c$.

10. $c\gets\min(10,b)$ and $f\gets\lfloor e/2^{c}\rfloor\cdot2^{c}$ ▷ *first leaf index of the rebuilt subtree containing* $e$
11. Compute $\mathit{leaf} _j=X _{0,j}$ for $f\le j < f+2^c$ using [Algorithm 1](#alg-kg), lines 4–7
12. $\mathit{lower}\gets\mathsf{merkle}(f,c,(\mathit{leaf} _{f+j}) _{j<2^c})$ ▷ *levels* $0..c$ *of that subtree*

Retrieve the rest of the authentication path from the upper levels of the Merkle tree, which are stored in $\mathsf{SK}$ as $\mathit{upper}$. For $z\ge b$ the sibling is the surrogate $X _{z,1}$, because $\lfloor e/2^z\rfloor=0$ there.

13. **for** $z=0,\dots,31$ **do**
14. &emsp;**if** $z < c$ **then** $s _z\gets$ entry $(\lfloor e/2^z\rfloor\oplus1)-f/2^z$ of level $z$ of $\mathit{lower}$
15. &emsp;**else** $s _z\gets$ entry $\lfloor e/2^z\rfloor\oplus1$ of $\mathit{upper}[z-c]$
16. **return** $\sigma=\mathrm{BE} _4(e)\mathbin{\Vert}R\mathbin{\Vert}\mathit{val} _0\mathbin{\Vert}\cdots\mathbin{\Vert}\mathit{val} _{79}\mathbin{\Vert}s _0\mathbin{\Vert}\cdots\mathbin{\Vert}s _{31}$

<details>
<summary>Forming the signature</summary>

![Forming the signature](images/signing-steps-8-16.png)

</details>


## Verifying

The verifier reads the leaf index $e$ from the first four bytes of the signature.
It uses $e$ to recompute the digits, address the chains and place the leaf in the tree.
The signature contains four fields.
Verification does not depend on $b$: a surrogate is a sibling like any other.

| Byte range | Field | Bytes |
|---|---|---:|
| $[0,4)$ | Leaf index $e$, big-endian | 4 |
| $[4,24)$ | Randomizer $R$ | 20 |
| $[24,1624)$ | 80 chain values $\mathit{val} _0,\ldots,\mathit{val} _{79}$ | 1,600 |
| $[1624,2264)$ | 32 siblings $s _0,\ldots,s _{31}$, starting at leaf level | 640 |

<a id="alg-verify"></a>
**Algorithm 3** $\mathsf{Verify}(\mathit{pk},m,\sigma)$ ([`Spec.verify`](https://github.com/ethereum/lean-xmss/blob/a9649307fe945d12f7afed23147a68f681dd03fd/formal/Scheme/Spec.lean#L233-L241))

- **Input** — public key $\mathit{pk}$, message $m$ and signature $\sigma$
- **Output** — accept or reject

Verifier rejects if any supplied input has an incorrect length.

1. **Reject** if $|\mathit{pk}|\ne40$, $|m|\ne40$ or $|\sigma|\ne2264$.
2. Split $\mathit{pk}$ into $P$ and $\mathit{root}$ in that order. Parse $\sigma$ as above: $e\gets\mathrm{BE}^{-1}(\sigma[0..4))$, and the chain values and siblings are split into 20-byte chunks.

Verifier computes the message digest using the supplied randomizer, public key,  message, and leaf index, and then derives the corresponding digits. It rejects if the sum of the digits is not equal to 160.

3. $x\gets\mathsf{digits}(\mathrm{Keccak256}(R\mathbin{\Vert}P\mathbin{\Vert}\mathit{root}\mathbin{\Vert}\mathit{FRAME}\mathbin{\Vert}m\mathbin{\Vert}\mathrm{BE} _4(e)))$
4. **Reject** if $\sum _{i=0}^{79}x _i\ne160$.

<details>
<summary>Recomputing the digits</summary>

![Recomputing the digits](images/verifying-steps-3-4.png)
</details>

Interpret the digits as the number of steps already taken in each chain. Then compute the all remaining steps to reach the end of each chain.

5. $p _{e,i}\gets\mathsf{chain}(P,e,i,\mathit{val} _i,x _i,3)$ for $0\le i<80$
6. $u\gets\mathrm{Th}(P,\mathrm{ADRS}(1,e),p _{e,0}\mathbin{\Vert}\cdots\mathbin{\Vert}p _{e,79})$

Using the siblings from the signature, the verifier climbs the tree from the leaf to the root and compares to the root from the public key.

7. **for** $z=0,\dots,31$ **do**
8. &emsp; $j\gets\lfloor e/2^z\rfloor$
9. &emsp; $b\gets u\mathbin{\Vert}s _z$ if $j$ is even, otherwise $b\gets s _z\mathbin{\Vert}u$
10. &emsp; $u\gets\mathrm{Th}(P,\mathrm{ADRS}(2,0,z+1,\lfloor j/2\rfloor),b)$
11. **Accept** if $u=\mathit{root}$, otherwise **reject**.

 <details>
<summary>Verifying the rest of the signature</summary>

![Verifying the rest of the signature](images/verifying-steps-5-11.png)
</details>

> [`Spec.wotsPkFromSig`](https://github.com/ethereum/lean-xmss/blob/a9649307fe945d12f7afed23147a68f681dd03fd/formal/Scheme/Spec.lean#L141-L145) reconstructs the leaf.
> [`Spec.climb`](https://github.com/ethereum/lean-xmss/blob/a9649307fe945d12f7afed23147a68f681dd03fd/formal/Scheme/Spec.lean#L116-L120) computes the root from the leaf and its siblings.
