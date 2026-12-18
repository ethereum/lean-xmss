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


<a id="def-tree"></a>
**Definition 3 (Tree).** The node at height $0$ and index $j$ is $X_{0,j}=\mathit{leaf}_j$. For $1\le z\le32$,

$$
X_{z,j}=\mathsf{node}_{z,j}(X_{z-1,2j}\mathbin{\Vert} X_{z-1,2j+1}),\qquad \mathsf{node}_{z,j}(y)=\mathrm{Th}\bigl(P,\mathrm{ADRS}(2,0,z,j),y\bigr)\quad(\text{\texttt{Spec.treeNode}}),
$$

the left child first; the address carries the height $z$ and index $j$ of the node being computed. The root is
$\mathit{root}=X_{32,0}$.

> Lean: `Spec.treeNode` (`Scheme/Spec.lean`:148–149)

<a id="def-merkle"></a>
**Definition 4 (Building levels).** $\mathsf{merkle}(\mathit{first},\mathit{height},\mathit{leaves})$ (`Spec.merkle`) takes the leaves from
index $\mathit{first}$ on (a multiple of $2^{\mathit{height}}$) and returns the levels $0..\mathit{height}$ of the
subtree above them, level $z$ holding the nodes from index $\mathit{first}/2^z$ on. It builds them bottom-up, one
whole level at a time, node $\mathit{first}/2^{z}+j$ of level $z$ hashed from entries $2j$ and $2j+1$ of level $z-1$
of the list.