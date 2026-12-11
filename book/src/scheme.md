# Scheme


## Keys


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

Compute secret keys from the seed, compute chains, leafs, and the tree. Produce public keys and secret keys.


<a id="def-sk"></a>
**Definition 10.2 (Secret key).** A secret key (`Spec.SecretKey`) is a tuple $\mathsf{SK}=(S,P,\mathit{prf},\mathit{root},\mathit{upper})$: the seed, the public
parameter, the randomizer secret, the root, and  $\mathit{upper}=(\mathit{upper}[0],\dots,\mathit{upper}[22])$ -- the top 23 layers of the tree


> Lean: `Spec.SecretKey` (`Scheme/Spec.lean`:153–160)

<a id="alg-kg"></a>

**Algorithm 1** $\mathsf{KeyGen}(S)$   (`Spec.keygen`)

- **Input:** seed $S$, 32 bytes
- **Output:** public key $\mathit{pk}$ (36 bytes), secret key $\mathsf{SK}$
1. Derive the public parameter (18 bytes) and the randomizer secret (32 bytes) from the seed: $o\gets\mathrm{SHAKE256}\bigl(\mathit{TAG}\mathbin{\Vert}\texttt{00 00}\mathbin{\Vert}\mathrm{BE}_{4}(0)\mathbin{\Vert}\mathrm{BE}_{4}(2^{32}-1)\mathbin{\Vert}\mathrm{ADRS}(9)\mathbin{\Vert}S,\ 50\bigr)$
2. $P\gets o[0..18)$;  $\mathit{prf}\gets o[18..50)$
3. For each leaf index derive 72 chain starts:
 **for** $e=0,1,\dots,2^{32}-1$ **do**

  $(\mathit{sk}_{e,0},\dots,\mathit{sk}_{e,71})\gets\mathsf{chunks}\bigl(\mathrm{SHAKE256}(P\mathbin{\Vert}\mathrm{ADRS}(5,e)\mathbin{\Vert}S,\ 1296),18\bigr)$

5. &emsp;**for** $i=0,\dots,71$ **do**
6. &emsp;&emsp;$p_{e,i}\gets\mathsf{chain}(P,e,i,\mathit{sk}_{e,i},0,3)$ ▷ *3 steps*
7. &emsp;$X_{0,e}\gets\mathrm{Th}(P,\mathrm{ADRS}(1,e),p_{e,0}\mathbin{\Vert}\cdots\mathbin{\Vert} p_{e,71})$
8. **for** $z=1,\dots,32$ **do** ▷ *`merkle`, level by level*
9. &emsp;**for** $j=0,\dots,2^{32-z}-1$ **do**
10. &emsp;&emsp;$X_{z,j}\gets\mathrm{Th}(P,\mathrm{ADRS}(2,0,z,j),X_{z-1,2j}\mathbin{\Vert} X_{z-1,2j+1})$
11. $\mathit{root}\gets X_{32,0}$
12. **return** $\mathit{pk}=\mathit{root}\mathbin{\Vert}P$,  $\mathsf{SK}=\bigl(S,P,\mathit{prf},\mathit{root},(\text{levels }10..32)\bigr)$

> Lean: `Spec.keygen` (`Scheme/Spec.lean`:162–171)

**Step by step.**

- **1–2.** One SHAKE256 call on a 72-byte input ([Definition 6.3](#def-derive)) yields 50 bytes: the public parameter
   $P$ (18 bytes) and the randomizer secret $\mathit{prf}$ (32 bytes). Cost: $1$ call of $\pi$.
- **3–4.** For each leaf index $e$, one SHAKE256 call yields the 72 chain starts, $1296$ bytes. Cost:
   $1+\lfloor1295/136\rfloor=10$ calls.
- **5–6.** Each chain is hashed 3 times, at addresses $\mathrm{ADRS}(0,e,i,0)$, $\mathrm{ADRS}(0,e,i,1)$, $\mathrm{ADRS}(0,e,i,2)$. Each
   step hashes $18+22+18=58$ bytes: $1$ call. Cost: $216$ calls per key.
- **7.** The 72 ends are hashed into the leaf: $18+22+1296=1336$ bytes, $\lfloor1336/136\rfloor+1=10$ calls.
   A one-time key thus costs $10+216+10=236$ calls.
- **8–10.** The tree is built bottom-up, level by level. Node $j$ of height $z$ hashes its two children,
   $18+22+36=76$ bytes: $1$ call; there are $2^{32}-1$ nodes.
- **11–12.** The public key is the root followed by $P$. The secret key keeps the seed, $P$,
   $\mathit{prf}$, the root and the levels of height $10$ to $32$ ($2^{23}-1$ nodes); the levels below are rebuilt at
   signing time.

<a id="obs-kgcost"></a>
**Observation 10.3 (Cost of key generation).** $\mathsf{KeyGen}$ makes $1+236\cdot2^{32}+(2^{32}-1)=237\cdot2^{32}=1{,}017{,}907{,}249{,}152$ calls of $\pi$, the bound of
`fixedCosts`.


## Signing

Reject for invalid inputs. Compute the randomizer, iterate. Open chains and compute paths. Output a signature.

## Verifying

Re

