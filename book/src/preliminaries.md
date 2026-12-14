# Preliminaries

## Integers and Addresses

<a id="def-int"></a>
**Definition 1 (Integer encodings).** For $a\ge 0$, $\mathrm{BE}_{\ell}(a)$ encodes
$a\bmod 256^\ell$ in $\ell$ bytes, most significant byte first. If
$x=\mathrm{BE}_{\ell}(a)$, then

$$
x_j=\left\lfloor a/256^{\ell-1-j}\right\rfloor\bmod 256
\qquad (0\le j<\ell).
$$

Conversely, $\mathrm{BE}^{-1}(x)=\sum_{j=0}^{\ell-1}x_j\,256^{\ell-1-j}$.
For example, leaf index $258$ is encoded as `00 00 01 02` in the message hash.

We write $x\mathbin{\Vert}y$ for concatenation, $x[a..b)$ for bytes $a$ through
$b-1$ (counting from zero), and $\lfloor x\rfloor_n$ for the first $n$ bytes.
$\mathsf{chunks}(x,s)$ cuts $x$ into consecutive pieces of $s$ bytes.
The last piece may be shorter.

> [`Spec.be`, `Spec.toNat` and `Spec.chunks`](https://github.com/ethereum/lean-xmss/blob/5856693ec1e5c07dab91dc6ec0325c71898e652d/formal/Scheme/Spec.lean#L77-L83)

<a id="def-adrs"></a>
**Definition 2 (Address).** For a type $t$ and words $k,w_2,w_3$, the 22-byte address is

$$
\mathrm{ADRS}(t,k,w_2,w_3)= \mathrm{BE}_{1}(0) \mathbin{\Vert} \mathrm{BE}_{8}(0) \mathbin{\Vert} \mathrm{BE}_{1}(t)\mathbin{\Vert}\mathrm{BE}_{4}(k)\mathbin{\Vert}\mathrm{BE}_{4}(w_2)\mathbin{\Vert}\mathrm{BE}_{4}(w_3).
$$

Omitted trailing arguments default to zero in [`Spec.adrs`](https://github.com/ethereum/lean-xmss/blob/5856693ec1e5c07dab91dc6ec0325c71898e652d/formal/Scheme/Spec.lean#L87-L88).

| Use | type | key pair $k$ | $w_2$ | $w_3$ | Lean |
|---|---|---|---|---|---|
| chain $i$ of key $e$, step leaving position $j$ | $0$ | $e$ | $i$ | $j$ | `CHAIN` |
| leaf of key $e$ (WOTS public key) | $1$ | $e$ | $0$ | $0$ | `WOTS_PK` |
| tree node $j$ at height $z$ | $2$ | $0$ | $z$ | $j$ | `TREE` |
| chain starts of key $e$ | $5$ | $e$ | $0$ | $0$ | `WOTS_PRF` |
| key derivation | $9$ | $0$ | $0$ | $0$ | `KEYS` |

<a id="def-digits"></a>
**Definition 3 (Digits).** The signer and verifier compute the same 32-byte
Keccak-256 output for a randomizer $R$, public parameter $P$, Merkle root,
leaf index $e$ and message $m$. The [scheme parameters](scheme.md#def-params)
specify the fixed prefix $\mathit{FRAME}$ for $m$.

$$
d=\mathrm{Keccak256}(R\mathbin{\Vert}P\mathbin{\Vert}\mathit{root}
\mathbin{\Vert}\mathit{FRAME}\mathbin{\Vert}m\mathbin{\Vert}\mathrm{BE}_4(e)).
$$

$\mathsf{digits}(P,\mathit{root},e,m,R)$ reads the first 20 bytes of $d$ as
80 base-4 digits, most significant digit first within each byte.

$$
x_{4j+k}=\left\lfloor d_j/4^{3-k}\right\rfloor\bmod 4,
\qquad 0\le j<20,\quad 0\le k<4.
$$

Byte $d_{19}$ supplies $x_{76},\ldots,x_{79}$. Bytes $d_{20},\ldots,d_{31}$ are unused.

<a id="ex-digits"></a>
**Example.** If $d_0=\texttt{b4}=10\,11\,01\,00_2$, then $(x_0,x_1,x_2,x_3)=(2,3,1,0)$.

> [`Spec.digits`](https://github.com/ethereum/lean-xmss/blob/5856693ec1e5c07dab91dc6ec0325c71898e652d/formal/Scheme/Spec.lean#L124-L126)

## Hash functions

<a id="def-th"></a>
**Definition 4 (Tweakable hash).** For a 20-byte public parameter $P$, a
22-byte address $a$ and a payload $x$, [`Spec.th`](https://github.com/ethereum/lean-xmss/blob/5856693ec1e5c07dab91dc6ec0325c71898e652d/formal/Scheme/Spec.lean#L90-L91) returns a 20-byte hash.

$$
\mathrm{Th}(P,a,x)=\lfloor \mathrm{Keccak256}(P\mathbin{\Vert}a\mathbin{\Vert}x)\rfloor_{20}.
$$

Keccak-256 and SHAKE256 both use the $\text{Keccak-f}[1600]$ permutation.
$\mathrm{Keccak256}(m)$ is Ethereum's 256-bit hash function (padding byte `01`).
$\mathrm{SHAKE256}(m,\ell)$ returns $\ell$ bytes as specified in FIPS 202 (padding byte `1F`).
