# Scheme

## Parameters

A table with main parameters of the scheme

<a id="def-params"></a>
**Definition 1 (Parameters).**

| Lean | Symbol | Value | Meaning |
|---|---|---|---|
| `N` | $n$ | $18$ | bytes of a hash value ($144$ bits) |
| `V` | $v$ | $72$ | WOTS+C chains per one-time key |
| `W` | $w$ | $4$ | positions per chain, so digits in $[4]$ (2 bits each), 3 steps per chain |
| `T` | $T$ | $147$ | target digit sum |
| `H` | $h$ | $32$ | tree height: $2^{32}$ one-time keys, one per leaf index |
| `CACHED` | $c^{\ast}$ | $10$ | the secret key stores tree levels $10..32$ |
| `MSG_LEN` | $\ell_m$ | $36$ | bytes of a message |
| `ATTEMPTS` | $A$ | $2^{32}$ | randomizer attempts per signature |
| `SIG` |  | $1894$ | $=4+n+vn+hn=4+18+1296+576$ bytes of a signature |

Domain strings: $\mathit{TAG}=$ `leanXMSS` (8 ASCII bytes `6c 65 61 6e 58 4d 53 53`),
$\mathit{CONTEXT}=$ `leanXMSS:n18:h32:w4v72T147` (26 ASCII bytes), and

$$
\mathit{FRAME}=\texttt{00}\mathbin{\Vert}\texttt{1a}\mathbin{\Vert}\mathit{CONTEXT}\quad(28\text{ bytes}),
$$

<a id="def-vars"></a>
**Definition 2 (Variables).**

| Lean | Symbol | Type/size | Semantics |
|---|---|---|---|
| `S` | $S$ | 32 bytes | Secret seed |
| `P` | $P$ | 18 bytes | Public parameter, derived from the seed |

## Key Generation

Compute secret keys from the seed, compute chains, leaves, and the tree. Produce public keys and secret keys.

<a id="def-sk"></a>
**Definition 3 (Secret key).** A secret key (`Spec.SecretKey`) is a tuple $\mathsf{SK}=(S,P,\mathit{prf},\mathit{root},\mathit{upper})$: the seed, the public
parameter, the randomizer secret, the root, and $\mathit{upper}=(\mathit{upper}[0],\dots,\mathit{upper}[22])$, the top 23 layers of the tree.

> Lean: `Spec.SecretKey` (`Scheme/Spec.lean`:153–160)

<a id="alg-kg"></a>
**Algorithm 1** $\mathsf{KeyGen}(S)$ (`Spec.keygen`)

- **Input:** seed $S$, 32 bytes
- **Output:** public key $\mathit{pk}$ (36 bytes), secret key $\mathsf{SK}$

1. Derive the public parameter (18 bytes) and the randomizer secret (32 bytes) from the seed: $o\gets\mathrm{SHAKE256}\bigl(\mathit{TAG}\mathbin{\Vert}\texttt{00 00}\mathbin{\Vert}\mathrm{BE}_{4}(0)\mathbin{\Vert}\mathrm{BE}_{4}(2^{32}-1)\mathbin{\Vert}\mathrm{ADRS}(9)\mathbin{\Vert}S,\ 50\bigr)$
2. $P\gets o[0..18)$; $\mathit{prf}\gets o[18..50)$
3. **for** $e=0,1,\dots,2^{32}-1$ **do** ▷ *for each leaf index, derive 72 chain starts*
4. &emsp;$(\mathit{sk}_{e,0},\dots,\mathit{sk}_{e,71})\gets\mathsf{chunks}\bigl(\mathrm{SHAKE256}(P\mathbin{\Vert}\mathrm{ADRS}(5,e)\mathbin{\Vert}S,\ 1296),18\bigr)$
5. &emsp;**for** $i=0,\dots,71$ **do**
6. &emsp;&emsp;$p_{e,i}\gets\mathsf{chain}(P,e,i,\mathit{sk}_{e,i},0,3)$ ▷ *3 steps*
7. &emsp;$X_{0,e}\gets\mathrm{Th}(P,\mathrm{ADRS}(1,e),p_{e,0}\mathbin{\Vert}\cdots\mathbin{\Vert} p_{e,71})$
8. **for** $z=1,\dots,32$ **do** ▷ *`merkle`, level by level*
9. &emsp;**for** $j=0,\dots,2^{32-z}-1$ **do**
10. &emsp;&emsp;$X_{z,j}\gets\mathrm{Th}(P,\mathrm{ADRS}(2,0,z,j),X_{z-1,2j}\mathbin{\Vert} X_{z-1,2j+1})$
11. $\mathit{root}\gets X_{32,0}$
12. **return** $\mathit{pk}=\mathit{root}\mathbin{\Vert}P$, $\mathsf{SK}=\bigl(S,P,\mathit{prf},\mathit{root},(\text{levels }10..32)\bigr)$

> Lean: `Spec.keygen` (`Scheme/Spec.lean`:162–171)

## Signing

<a id="alg-sign"></a>

**Algorithm 2** $\mathsf{Sign}(\mathsf{SK},e,m)$   (`Spec.sign`, `Spec.randomizer`, `Spec.path`)

- **Input:** $\mathsf{SK}=(S,P,\mathit{prf},\mathit{root},\mathit{upper})$, leaf index $e$, message $m$
- **Output:** signature $\sigma$ (1894 bytes) or $\bot$
1. **if** $|m|\ne36$ or $e\ge2^{32}$ **then** **return** $\bot$
2. $R_0\gets\mathrm{BE}^{-1}\bigl(\lfloor \mathrm{Keccak256}(\mathit{prf}\mathbin{\Vert}P\mathbin{\Vert}\mathit{FRAME}\mathbin{\Vert} m\mathbin{\Vert}\mathrm{BE}_{4}(e))\rfloor_{18}\bigr)$
3. **for** $c=0,1,\dots,2^{32}-1$ **do** ▷ *`iterating randomizer`*
4. &emsp;$R\gets\mathrm{BE}_{18}\bigl((R_0+c)\bmod2^{144}\bigr)$
5. &emsp;$d\gets\mathrm{Keccak256}(R\mathbin{\Vert}P\mathbin{\Vert}\mathit{root}\mathbin{\Vert}\mathit{FRAME}\mathbin{\Vert} m\mathbin{\Vert}\mathrm{BE}_{4}(e))$;  $x\gets\mathsf{digits}(d)$
6. &emsp;**if** $\sum_ix_i=147$ **then** **go to** line 8 with $(R,x)$
7. **return** $\bot$ ▷ *reached only if no randomizer yields the target sum 147*
8. $(\mathit{sk}_{e,i})_{i<72}\gets\mathsf{chunks}\bigl(\mathrm{SHAKE256}(P\mathbin{\Vert}\mathrm{ADRS}(5,e)\mathbin{\Vert}S,1296),18\bigr)$
9. $\mathit{val}_i\gets\mathsf{chain}(P,e,i,\mathit{sk}_{e,i},0,x_i)$ for $i<72$ ▷ *chain $i$ opened at position $x_i$*
10. $f\gets\lfloor e/2^{10}\rfloor\cdot2^{10}$ ▷ *`path`: first leaf under the height-10 node above $e$*
11. compute $\mathit{leaf}_{f},\dots,\mathit{leaf}_{f+1023}$ as in [Algorithm 1](#alg-kg) lines 4–7
12. $\mathit{lower}\gets\mathsf{merkle}(f,10,(\mathit{leaf}_{f+j})_{j<1024})$ ▷ *levels $0..10$ of that subtree*
13. **for** $z=0,\dots,31$ **do**
14. &emsp;**if** $z<10$ **then** $s_z\gets$ entry $(\lfloor e/2^z\rfloor\oplus1)-f/2^z$ of level $z$ of $\mathit{lower}$
15. &emsp;**else** $s_z\gets$ entry $\lfloor e/2^z\rfloor\oplus1$ of $\mathit{upper}[z-10]$
16. **return** $\sigma=\mathrm{LE}_{4}(e)\mathbin{\Vert} R\mathbin{\Vert}\mathit{val}_0\mathbin{\Vert}\cdots\mathbin{\Vert}\mathit{val}_{71}\mathbin{\Vert} s_0\mathbin{\Vert}\cdots\mathbin{\Vert} s_{31}$

> Lean: `Spec.randomizer, Spec.path, Spec.sign` (`Scheme/Spec.lean`:174–203)



## Verifying

Recompute the digest, check the digit sum, complete each chain to its end, hash the leaf, climb to the root, compare.
