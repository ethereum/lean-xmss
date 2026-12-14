# Scheme

## Parameters

The [Lean specification](https://github.com/ethereum/lean-xmss/blob/5856693ec1e5c07dab91dc6ec0325c71898e652d/formal/Scheme/Spec.lean#L33-L55) uses **160-bit hash values**.
Each two-bit digit selects one of four positions on a WOTS+C chain, so a
160-bit digest supplies exactly 80 digits.

<a id="def-params"></a>
**Definition 1 (Parameters).**

| Lean | Symbol | Value | Meaning |
|---|---|---|---|
| `N` | $n$ | $20$ | Bytes per hash value |
| `V` | $v$ | $80$ | WOTS+C chains per one-time key |
| `W` | $w$ | $4$ | Positions per chain, including the start |
| `T` | $T$ | $160$ | Required sum of the 80 digits |
| `H` | $h$ | $32$ | Tree height, giving $2^{32}$ one-time keys |
| `CACHED` | $c^{\ast}$ | $10$ | Lowest tree level stored in the secret key |
| `MSG_LEN` | $\ell_m$ | $40$ | Bytes per message |
| `ATTEMPTS` | $A$ | $2^{32}$ | Maximum randomizer attempts per signature |
| `SIG` | $n+vn+hn$ | $2260$ | Bytes per signature |

The key derivation tag $\mathit{TAG}$ is the eight ASCII bytes of `leanXMSS`.
The message context $\mathit{CONTEXT}$ is the 18 ASCII bytes of `leanXMSS:h32w4T160`.
Prefixing the context with a zero byte and its one-byte length (`12` in hexadecimal)
gives the 20-byte frame used in both signing hashes.

$$
\mathit{FRAME}=\texttt{00}\mathbin{\Vert}\texttt{12}\mathbin{\Vert}\mathit{CONTEXT}.
$$

<a id="def-vars"></a>
**Definition 2 (Variables).**

| Lean | Symbol | Size | Meaning |
|---|---|---|---|
| `S` | $S$ | 32 bytes | Uniformly random secret seed |
| `P` | $P$ | 20 bytes | Public parameter derived from the seed |
| `prf` | $\mathit{prf}$ | 32 bytes | Secret used to derive the initial randomizer |
| `root` | $\mathit{root}$ | 20 bytes | Merkle root |
| `pk` | $\mathit{pk}$ | 40 bytes | $\mathit{root}\mathbin{\Vert}P$ |
| `R` | $R$ | 20 bytes | Randomizer included in the signature |

### Security bound

For one key, the [Lean security theorem](https://github.com/ethereum/lean-xmss/blob/5856693ec1e5c07dab91dc6ec0325c71898e652d/formal/Statements/Security.lean)
proves **159 bits of strong unforgeability under chosen-message attack** in the
random permutation model. If the adversary's charged work is bounded by $q\ge 1$,
its probability of forgery is at most $q\cdot 2^{-159}$. The bound counts the
adversary's forward and inverse permutation queries and the permutation calls
made during final verification. It excludes key generation and signing.

The theorem assumes a uniform seed and the deterministic signer below.
**The caller must never sign twice at the same leaf index under one key.**
The caller tracks used indices. The secret key contains no such record.

## Key Generation

<a id="def-sk"></a>
**Definition 3 (Secret key).** The [secret key](https://github.com/ethereum/lean-xmss/blob/5856693ec1e5c07dab91dc6ec0325c71898e652d/formal/Scheme/Spec.lean#L149-L154)
is $\mathsf{SK}=(S,P,\mathit{prf},\mathit{root},\mathit{upper})$.
The cache $\mathit{upper}[k]$ holds tree level $10+k$ for $0\le k\le 22$.

<a id="alg-kg"></a>
**Algorithm 1** $\mathsf{KeyGen}(S)$ ([`Spec.keygen`](https://github.com/ethereum/lean-xmss/blob/5856693ec1e5c07dab91dc6ec0325c71898e652d/formal/Scheme/Spec.lean#L159-L166))

- **Input** — a 32-byte seed $S$
- **Output** — a 40-byte public key $\mathit{pk}$ and secret key $\mathsf{SK}$

The key derivation prefix binds the first and last leaf indices. Four zero
bytes separate the tag from the first index.

$$
B=\mathit{TAG}\mathbin{\Vert}\texttt{00 00 00 00}\mathbin{\Vert}
\mathrm{BE}_4(0)\mathbin{\Vert}\mathrm{BE}_4(2^{32}-1).
$$

1. $o\gets\mathrm{SHAKE256}(B\mathbin{\Vert}\mathrm{ADRS}(9)\mathbin{\Vert}S,52)$
2. $P\gets o[0..20)$ and $\mathit{prf}\gets o[20..52)$
3. **for** $e=0,1,\dots,2^{32}-1$ **do**
4. &emsp;$(\mathit{sk}_{e,i})_{i<80}\gets\mathsf{chunks}\bigl(\mathrm{SHAKE256}(P\mathbin{\Vert}\mathrm{ADRS}(5,e)\mathbin{\Vert}S,1600),20\bigr)$
5. &emsp;**for** $i=0,\dots,79$ **do**
6. &emsp;&emsp;$p_{e,i}\gets\mathsf{chain}(P,e,i,\mathit{sk}_{e,i},0,3)$
7. &emsp;$X_{0,e}\gets\mathrm{Th}(P,\mathrm{ADRS}(1,e),p_{e,0}\mathbin{\Vert}\cdots\mathbin{\Vert}p_{e,79})$
8. **for** $z=1,\dots,32$ **do**
9. &emsp;**for** $j=0,\dots,2^{32-z}-1$ **do**
10. &emsp;&emsp;$X_{z,j}\gets\mathrm{Th}(P,\mathrm{ADRS}(2,0,z,j),X_{z-1,2j}\mathbin{\Vert} X_{z-1,2j+1})$
11. $\mathit{root}\gets X_{32,0}$
12. **return** $\mathit{pk}=\mathit{root}\mathbin{\Vert}P$, $\mathsf{SK}=\bigl(S,P,\mathit{prf},\mathit{root},(\text{levels }10..32)\bigr)$

## Signing

The caller supplies an unused leaf index $e$. The signer tries successive
randomizers until the [digits](preliminaries.md#def-digits) sum to $160$.
It then reveals each [chain](XMSS.md#def-chain) at the position specified by its digit.

<a id="alg-sign"></a>
**Algorithm 2** $\mathsf{Sign}(\mathsf{SK},e,m)$ ([`Spec.randomizer`, `Spec.path` and `Spec.sign`](https://github.com/ethereum/lean-xmss/blob/5856693ec1e5c07dab91dc6ec0325c71898e652d/formal/Scheme/Spec.lean#L170-L197))

- **Input** — secret key $\mathsf{SK}$, leaf index $e\in\mathbb{N}$ and message $m$
- **Output** — a 2,260-byte signature $\sigma$ or failure $\bot$

1. **if** $|m|\ne40$ or $e\ge2^{32}$ **then return** $\bot$
2. $R_0\gets\mathrm{BE}^{-1}\bigl(\lfloor \mathrm{Keccak256}(\mathit{prf}\mathbin{\Vert}P\mathbin{\Vert}\mathit{FRAME}\mathbin{\Vert}m\mathbin{\Vert}\mathrm{BE}_{4}(e))\rfloor_{20}\bigr)$
3. **for** $c=0,1,\dots,2^{32}-1$ **do**
4. &emsp;$R\gets\mathrm{BE}_{20}\bigl((R_0+c)\bmod2^{160}\bigr)$
5. &emsp;$x\gets\mathsf{digits}(P,\mathit{root},e,m,R)$
6. &emsp;**if** $\sum_{i=0}^{79}x_i=160$ **then go to** line 8 with $(R,x)$
7. **return** $\bot$ ▷ *all attempts failed*
8. Derive $(\mathit{sk}_{e,i})_{i<80}$ as in [Algorithm 1](#alg-kg), line 4
9. $\mathit{val}_i\gets\mathsf{chain}(P,e,i,\mathit{sk}_{e,i},0,x_i)$ for $0\le i<80$
10. $f\gets\lfloor e/2^{10}\rfloor\cdot2^{10}$ ▷ *first leaf under the height-10 node above $e$*
11. Compute $\mathit{leaf}_j=X_{0,j}$ for $f\le j<f+1024$ using [Algorithm 1](#alg-kg), lines 4–7
12. $\mathit{lower}\gets\mathsf{merkle}(f,10,(\mathit{leaf}_{f+j})_{j<1024})$ ▷ *levels $0..10$ of that subtree*
13. **for** $z=0,\dots,31$ **do**
14. &emsp;**if** $z<10$ **then** $s_z\gets$ entry $(\lfloor e/2^z\rfloor\oplus1)-f/2^z$ of level $z$ of $\mathit{lower}$
15. &emsp;**else** $s_z\gets$ entry $\lfloor e/2^z\rfloor\oplus1$ of $\mathit{upper}[z-10]$
16. **return** $\sigma=R\mathbin{\Vert}\mathit{val}_0\mathbin{\Vert}\cdots\mathbin{\Vert}\mathit{val}_{79}\mathbin{\Vert}s_0\mathbin{\Vert}\cdots\mathbin{\Vert}s_{31}$

## Verifying

The verifier receives $e$ separately. It uses $e$ to recompute the digits,
address the chains and place the leaf in the tree. The signature contains
three fields, with byte offsets counted from zero and end offsets excluded.

| Byte range | Field | Bytes |
|---|---|---:|
| $[0,20)$ | Randomizer $R$ | 20 |
| $[20,1620)$ | 80 chain values $\mathit{val}_0,\ldots,\mathit{val}_{79}$ | 1,600 |
| $[1620,2260)$ | 32 siblings $s_0,\ldots,s_{31}$, starting at leaf level | 640 |

<a id="alg-verify"></a>
**Algorithm 3** $\mathsf{Verify}(\mathit{pk},e,m,\sigma)$ ([`Spec.verify`](https://github.com/ethereum/lean-xmss/blob/5856693ec1e5c07dab91dc6ec0325c71898e652d/formal/Scheme/Spec.lean#L199-L206))

- **Input** — public key $\mathit{pk}$, leaf index $e\in\mathbb{N}$, message $m$ and signature $\sigma$
- **Output** — accept or reject

1. **Reject** if $|\mathit{pk}|\ne40$, $e\ge2^{32}$, $|m|\ne40$ or $|\sigma|\ne2260$.
2. Split $\mathit{pk}$ into $\mathit{root}$ and $P$ in that order. Parse $\sigma$ as above, splitting the chain values and siblings into 20-byte chunks.
3. $x\gets\mathsf{digits}(P,\mathit{root},e,m,R)$
4. **Reject** if $\sum_{i=0}^{79}x_i\ne160$.
5. $p_i\gets\mathsf{chain}(P,e,i,\mathit{val}_i,x_i,3)$ for $0\le i<80$
6. $u\gets\mathrm{Th}(P,\mathrm{ADRS}(1,e),p_0\mathbin{\Vert}\cdots\mathbin{\Vert}p_{79})$
7. **for** $z=0,\dots,31$ **do**
8. &emsp;$j\gets\lfloor e/2^z\rfloor$
9. &emsp;$b\gets u\mathbin{\Vert}s_z$ if $j$ is even, otherwise $b\gets s_z\mathbin{\Vert}u$
10. &emsp;$u\gets\mathrm{Th}(P,\mathrm{ADRS}(2,0,z+1,\lfloor j/2\rfloor),b)$
11. **Accept** if $u=\mathit{root}$, otherwise **reject**.

The verifier checks only the supplied randomizer. Once the sum check passes,
the number of remaining chain steps is fixed. Each chain has three steps,
and the signer has already taken $160$ steps to produce the disclosed values.

$$
\sum_{i=0}^{79}(3-x_i)=3\cdot 80-160=80.
$$

> [`Spec.wotsPkFromSig`](https://github.com/ethereum/lean-xmss/blob/5856693ec1e5c07dab91dc6ec0325c71898e652d/formal/Scheme/Spec.lean#L136-L140) reconstructs the leaf.
> [`Spec.climb`](https://github.com/ethereum/lean-xmss/blob/5856693ec1e5c07dab91dc6ec0325c71898e652d/formal/Scheme/Spec.lean#L111-L114) computes the root from the leaf and its siblings.
