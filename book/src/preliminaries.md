# Preliminaries

## Integers and Addresses

<a id="def-int"></a>
**Definition 1 (Integer encodings).** For $a\ge 0$, $\mathrm{BE} _{\ell}(a)$ encodes
$a\bmod 256^\ell$ in $\ell$ bytes, most significant byte first. If
$x=\mathrm{BE} _{\ell}(a)$, then

$$
x _j=\left\lfloor a/256^{\ell-1-j}\right\rfloor\bmod 256
\qquad (0\le j<\ell).
$$

Conversely, $\mathrm{BE}^{-1}(x)=\sum _{j=0}^{\ell-1}x _j\,256^{\ell-1-j}$.
For example, leaf index $258$ is encoded as `00 00 01 02` in the message hash.

We write $x\mathbin{\Vert}y$ for concatenation, $x[a..b)$ for bytes $a$ through
$b-1$ (counting from zero), and $\lfloor x\rfloor _n$ for the first $n$ bytes.
$\mathsf{chunks}(x,s)$ cuts $x$ into consecutive pieces of $s$ bytes.
The last piece may be shorter.

> [`Spec.be`, `Spec.toNat` and `Spec.chunks`](https://github.com/ethereum/lean-xmss/blob/a9649307fe945d12f7afed23147a68f681dd03fd/formal/Scheme/Spec.lean#L82-L88)

<a id="def-adrs"></a>
**Definition 2 (Address).** For a type $t$ and words $k,w _2,w _3$, the 22-byte address is

$$
\mathrm{ADRS}(t,k,w _2,w _3)= \mathrm{BE} _{1}(0) \mathbin{\Vert} \mathrm{BE} _{8}(0) \mathbin{\Vert} \mathrm{BE} _{1}(t)\mathbin{\Vert}\mathrm{BE} _{4}(k)\mathbin{\Vert}\mathrm{BE} _{4}(w _2)\mathbin{\Vert}\mathrm{BE} _{4}(w _3).
$$

Omitted trailing arguments default to zero in [`Spec.adrs`](https://github.com/ethereum/lean-xmss/blob/a9649307fe945d12f7afed23147a68f681dd03fd/formal/Scheme/Spec.lean#L92-L93).

| Use | type | key pair $k$ | $w _2$ | $w _3$ | Lean |
|---|---|---|---|---|---|
| chain $i$ of key $e$, step leaving position $j$ | $0$ | $e$ | $i$ | $j$ | `CHAIN` |
| leaf of key $e$ (WOTS public key) | $1$ | $e$ | $0$ | $0$ | `WOTS_PK` |
| tree node $j$ at height $z$ | $2$ | $0$ | $z$ | $j$ | `TREE` |
| chain starts of key $e$ | $5$ | $e$ | $0$ | $0$ | `WOTS_PRF` |
| surrogate at height $z$ of a pruned key | $8$ | $0$ | $z$ | $1$ | `SURROGATE` |
| key derivation | $9$ | $0$ | $0$ | $0$ | `KEYS` |

<a id="def-digits"></a>
**Definition 3 (Digits).** The signer and verifier compute the same 32-byte
Keccak-256 output $d$ for a randomizer $R$, public parameter $P$, Merkle root,
leaf index $e$ and message $m$. The [scheme parameters](scheme.md#def-params)
specify the fixed prefix $\mathit{FRAME}$ for $m$.

$$
d=\mathrm{Keccak256}(R\mathbin{\Vert}P\mathbin{\Vert}\mathit{root}
\mathbin{\Vert}\mathit{FRAME}\mathbin{\Vert}m\mathbin{\Vert}\mathrm{BE} _4(e)).
$$

$\mathsf{digits}(d)$ reads the first 20 bytes of $d$ as
80 base-4 digits, most significant digit first within each byte.

$$
x _{4j+k}=\left\lfloor d _j/4^{3-k}\right\rfloor\bmod 4,
\qquad 0\le j<20,\quad 0\le k<4.
$$

Byte $d _{19}$ supplies $x _{76},\ldots,x _{79}$. Bytes $d _{20},\ldots,d _{31}$ are unused.

<a id="ex-digits"></a>
**Example.** If $d _0=\texttt{b4}=10\,11\,01\,00 _2$, then $(x _0,x _1,x _2,x _3)=(2,3,1,0)$.

> [`Spec.digits`](https://github.com/ethereum/lean-xmss/blob/a9649307fe945d12f7afed23147a68f681dd03fd/formal/Scheme/Spec.lean#L129-L131)

## Hash functions

<a id="def-th"></a>
**Definition 4 (Tweakable hash).** For a 20-byte public parameter $P$, a
22-byte address $a$ and a payload $x$, [`Spec.th`](https://github.com/ethereum/lean-xmss/blob/a9649307fe945d12f7afed23147a68f681dd03fd/formal/Scheme/Spec.lean#L95-L96) returns a 20-byte hash.

$$
\mathrm{Th}(P,a,x)=\lfloor \mathrm{Keccak256}(P\mathbin{\Vert}a\mathbin{\Vert}x)\rfloor _{20}.
$$

Keccak-256 and SHAKE256 both use the $\text{Keccak-f}[1600]$ permutation.
$\mathrm{Keccak256}(m)$ is Ethereum's 256-bit hash function (padding byte `01`).
$\mathrm{SHAKE256}(m,\ell)$ returns $\ell$ bytes as specified in FIPS 202 (padding byte `1F`).
