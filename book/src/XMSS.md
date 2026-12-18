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

> [`Spec.chain`](https://github.com/ethereum/lean-xmss/blob/a9649307fe945d12f7afed23147a68f681dd03fd/formal/Scheme/Spec.lean#L124-L125)

<a id="def-leaf"></a>
**Definition 2 (Leaf).** For each chain start $\mathit{sk} _{e,i}$ from
[Algorithm 1](scheme.md#alg-kg), the endpoint is
$p _{e,i}=\mathsf{chain}(P,e,i,\mathit{sk} _{e,i},0,3)$.
Hashing the 1,600 bytes of endpoints in chain order gives a 20-byte leaf.

$$
\mathit{leaf} _e=\mathrm{Th}\bigl(P,\mathrm{ADRS}(1,e),\ p _{e,0}\mathbin{\Vert}p _{e,1}\mathbin{\Vert}\cdots\mathbin{\Vert}p _{e,79}\bigr).
$$

> [`Spec.wotsSecrets` and `Spec.wotsPk`](https://github.com/ethereum/lean-xmss/blob/a9649307fe945d12f7afed23147a68f681dd03fd/formal/Scheme/Spec.lean#L133-L139)


<a id="def-tree"></a>
**Definition 3 (Tree).** The node at height $0$ and index $j$ is $X_{0,j}=\mathit{leaf}_j$. For $1\le z\le32$,

$$
X_{z,j}=\mathsf{node}_{z,j}(X_{z-1,2j}\mathbin{\Vert} X_{z-1,2j+1}),\qquad \mathsf{node}_{z,j}(y)=\mathrm{Th}\bigl(P,\mathrm{ADRS}(2,0,z,j),y\bigr)\quad(\text{\texttt{Spec.treeNode}}),
$$

the left child first; the address carries the height $z$ and index $j$ of the node being computed. The root is
$\mathit{root}=X_{32,0}$.

> [`Spec.treeNode`](https://github.com/ethereum/lean-xmss/blob/a9649307fe945d12f7afed23147a68f681dd03fd/formal/Scheme/Spec.lean#L147-L148)

<a id="def-merkle"></a>
**Definition 4 (Building levels).** $\mathsf{merkle}(\mathit{first},\mathit{height},\mathit{leaves})$ (`Spec.merkle`) takes the leaves from
index $\mathit{first}$ on (a multiple of $2^{\mathit{height}}$) and returns the levels $0..\mathit{height}$ of the
subtree above them, level $z$ holding the nodes from index $\mathit{first}/2^z$ on. It builds them bottom-up, one
whole level at a time, node $\mathit{first}/2^{z}+j$ of level $z$ hashed from entries $2j$ and $2j+1$ of level $z-1$
of the list.

> [`Spec.merkle`](https://github.com/ethereum/lean-xmss/blob/a9649307fe945d12f7afed23147a68f681dd03fd/formal/Scheme/Spec.lean#L105-L113)

<a id="def-pruned"></a>
**Definition 5 (Pruned tree and surrogates).** A key pruned at $b\le32$ has only the leaves $0,\dots,2^b-1$ and the nodes above them, up to $X _{b,0}$. At each height $b\le z\le31$, the path from $X _{b,0}$ to the root needs the sibling $X _{z,1}$, the root of the subtree above the leaves $2^z,\dots,2^{z+1}-1$. A pruned key does not compute that subtree. It sets $X _{z,1}$ to a *surrogate*, 20 bytes derived from the seed $S$:

$$
X _{z,1}=\mathrm{SHAKE256}\bigl(P\mathbin{\Vert}\mathrm{ADRS}(8,0,z,1)\mathbin{\Vert}S,\ 20\bigr),\qquad
X _{z+1,0}=\mathsf{node} _{z+1,0}(X _{z,0}\mathbin{\Vert}X _{z,1}).
$$

With $b=32$ there are no surrogates and the key is the whole tree. The verifier treats a surrogate as any other sibling, so verification is the same for every $b$.

> [`Spec.surrogate` and `Spec.spine`](https://github.com/ethereum/lean-xmss/blob/a9649307fe945d12f7afed23147a68f681dd03fd/formal/Scheme/Spec.lean#L154-L171)
