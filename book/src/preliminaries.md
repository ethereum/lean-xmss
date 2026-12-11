# Preliminaries

## Integers and Addresses

<a id="def-int"></a>
**Definition 1 (Integer encodings).** For a width $\ell$ and an integer $a\ge0$:

$$
\begin{aligned} \mathrm{BE}_{\ell}(a)&=\bigl(\lfloor a/256^{\ell-1}\rfloor\bmod 256,\ \dots,\ \lfloor a/256\rfloor\bmod256,\ a\bmod256\bigr) &&\text{(big-endian, \texttt{Spec.be})},\\ \mathrm{LE}_{\ell}(a)&=\bigl(a\bmod256,\ \lfloor a/256\rfloor\bmod256,\ \dots,\ \lfloor a/256^{\ell-1}\rfloor\bmod256\bigr) &&\text{(little-endian, \texttt{Spec.le})}. \end{aligned}
$$

Both encode $a\bmod 256^{\ell}$. Conversely, for a byte string $x=x_0\cdots x_{k-1}$,
$\mathrm{BE}^{-1}(x)=\sum_j x_j\,256^{k-1-j}$ (`Spec.toNat`) and $\mathrm{LE}^{-1}(x)=\sum_j x_j\,256^{j}$
(`Spec.ofLe`).

$\mathsf{chunks}(x,s)$ cuts $x$ into consecutive pieces of $s$ bytes, the last possibly
shorter (`Spec.chunks`).

> Lean: `Spec.be, Spec.le, Spec.toNat, Spec.ofLe, Spec.chunks` (`Scheme/Spec.lean`:75–89)


<a id="def-adrs"></a>
**Definition 2 (Address).** For a type $t$ and words $k,w_2,w_3$, the 22-byte address is

$$
\mathrm{ADRS}(t,k,w_2,w_3)= \mathrm{BE}_{1}(0) \mathbin{\Vert} \mathrm{BE}_{8}(0) \mathbin{\Vert} \mathrm{BE}_{1}(t)\mathbin{\Vert}\mathrm{BE}_{4}(k)\mathbin{\Vert}\mathrm{BE}_{4}(w_2)\mathbin{\Vert}\mathrm{BE}_{4}(w_3)\qquad(\text{\texttt{Spec.adrs}}),
$$

| Use | type | key pair $k$ | $w_2$ | $w_3$ | Lean |
|---|---|---|---|---|---|
| chain $i$ of key $e$, step leaving position $j$ | $0$ | $e$ | $i$ | $j$ | `CHAIN` |
| leaf of key $e$ (WOTS public key) | $1$ | $e$ | $0$ | $0$ | `WOTS_PK` |
| tree node $j$ at height $z$ | $2$ | $0$ | $z$ | $j$ | `TREE` |
| chain starts of key $e$ | $5$ | $e$ | $0$ | $0$ | `WOTS_PRF` |
| key derivation | $9$ | $0$ | $0$ | $0$ | `KEYS` |

<a id="def-digits"></a>
**Definition 7.2 (Digits).** For an 32-byte value $d= (d_0,d_1,\ldots,d_{31})$ its 72 digits are defined as follows:
$$
d =  \underbrace{x_0x_1x_2x_3}_{d_0 = 64x_0+ 16x_1+4x_2+x_3}||\underbrace{x_4x_5x_6x_7}_{d_1 = 64x_4+ 16x_5+4x_6+x_7}||\cdots ||\underbrace{x_{68}x_{69}x_{70}x_{71}}_{d_{17}}||d_{18}||d_{19}||\cdots||d_{31}
$$
Bytes $18..31$ of the $d$ are ignored.

> Lean: `Spec.digits` (`Scheme/Spec.lean`:128–132)

<a id="ex-digits"></a>
**Example 7.3.** If $d_0=\texttt{b4}=10\,11\,01\,00_2$, then $(x_0,x_1,x_2,x_3)=(2,3,1,0)$.

## Hash functions

<a id="def-th"></a>
**Definition 3 (Tweakable hash).** For an 18-byte public parameter $P$, an address $a$ and a payload $x$:

$$
\mathrm{Th}(P,a,x)=\lfloor \mathrm{Keccak256}(P\mathbin{\Vert} a\mathbin{\Vert} x)\rfloor_{18}\qquad(\text{\texttt{Spec.th}}).
$$

All hash functions are built on the $\text{Keccak-f}[1600]$ permutation, separated by different padding schemes.
$\mathrm{Keccak256}(m)$ is the 256-bit hash function Keccak-256 as used by Ethereum (padding byte `01`) and $\mathrm{SHAKE256}(m,outputlen)$ is defined in FIPS 202 (padding byte `1F`).
