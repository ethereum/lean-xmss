# Preliminaries

## Integers and Addresses


<a id="def-int"></a>
**Definition 1 (Integer encodings).** For a width $\ell$ and an integer $a\ge0$:
$$
\begin{aligned} \mathrm{BE}_{\ell}(a)&=\bigl(\lfloor a/256^{\ell-1}\rfloor\bmod 256,\ \dots,\ \lfloor a/256\rfloor\bmod256,\ a\bmod256\bigr) &&\text{(big-endian, \texttt{Spec.be})},\\ \mathrm{LE}_{\ell}(a)&=\bigl(a\bmod256,\ \lfloor a/256\rfloor\bmod256,\ \dots,\ \lfloor a/256^{\ell-1}\rfloor\bmod256\bigr) &&\text{(little-endian, \texttt{Spec.le})}. \end{aligned}
$$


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

## Hash functions

<a id="def-th"></a>
**Definition 3 (Tweakable hash).** For an 18-byte public parameter $P$, an address $a$ and a payload $x$:

$$
\mathrm{Th}(P,a,x)=\lfloor \mathrm{Keccak256}(P\mathbin{\Vert} a\mathbin{\Vert} x)\rfloor_{18}\qquad(\text{\texttt{Spec.th}}).
$$

All hash functions are built on the $ \mathrm{Keccak-f[1600]}$ permutation, separated by different padding schemes.
$ \mathrm{Keccak256}$ is the Keccak-256 as used by Ethereum (padding byte `01`) and SHAKE256 is defined in FIPS 202  (padding byte `1F`).