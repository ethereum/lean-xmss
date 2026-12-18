# XMSS

Each leaf of the Merkle tree commits to one WOTS+C public key.
The key consists of the endpoints of 80 hash chains.

<a id="def-chain"></a>
**Definition 1 (Chains).** For public parameter $P$, leaf index $e$ and chain
index $0\le i<80$, a step from position $j$ to $j+1$ applies the
[tweakable hash](preliminaries.md#def-th) with a step-specific address.

$$
F _j(y)=\mathrm{Th}\bigl(P,\mathrm{ADRS}(0,e,i,j),y\bigr).
$$

Starting with a 20-byte value $u$ at position $s$, the chain advances to position
$t$ for $0\le s\le t\le 3$.

$$
\mathsf{chain}(P,e,i,u,s,t)=
\begin{cases}
u & s=t,\cr
(F _{t-1}\circ\cdots\circ F _s)(u) & s < t.
\end{cases}
$$

Note that **all $\mathrm{ADRS}$ values** used in the chain function are **specific to the leaf index $e$, the chain index $i$ and the step $j$**, ensuring that each chain element is uniquely addressed within the Merkle tree structure.

For example, if digit $x _i=2$, the signer reveals $F _1(F _0(u))$.
The verifier applies $F _2$ to recover the endpoint.

> [`Spec.chain`](https://github.com/ethereum/lean-xmss/blob/82b7ec6d37acbf8984e09b7b8d57dd1cf517ea44/formal/Scheme/Spec.lean#L119-L120)

<a id="def-leaf"></a>
**Definition 2 (Leaf).** For each chain start $\mathit{sk} _{e,i}$ from
[Algorithm 1](scheme.md#alg-kg), the endpoint is
$p _{e,i}=\mathsf{chain}(P,e,i,\mathit{sk} _{e,i},0,3)$.
Hashing the 1,600 bytes of endpoints in chain order gives a 20-byte leaf.

$$
\mathit{leaf} _e=\mathrm{Th}\bigl(P,\mathrm{ADRS}(1,e),\ p _{e,0}\mathbin{\Vert}p _{e,1}\mathbin{\Vert}\cdots\mathbin{\Vert}p _{e,79}\bigr).
$$

> [`Spec.wotsSecrets` and `Spec.wotsPk`](https://github.com/ethereum/lean-xmss/blob/82b7ec6d37acbf8984e09b7b8d57dd1cf517ea44/formal/Scheme/Spec.lean#L128-L134)
