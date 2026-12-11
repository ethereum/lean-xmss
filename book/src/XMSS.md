# XMSS

Here we provide supplementary functions that implement that the XMSS scheme within lean-XMSS.



<a id="def-chain"></a>
**Definition 1 (Chains).** For $P$, a leaf index $e$, a chain $i<72$, a value $u$ and positions $s\le t$ (`Spec.chain`):

$$
\mathsf{chain}(P,e,i,u,s,t)=F_{t-1}\bigl(\cdots F_{s+1}(F_s(u))\cdots\bigr),\qquad F_j(y)=\mathrm{Th}\bigl(P,\mathrm{ADRS}(0,e,i,j),y\bigr).
$$

> Lean: `Spec.chain` (`Scheme/Spec.lean`:125–126)

<a id="def-leaf"></a>
**Definition 2 (Leaf).** For key $e$ with chain starts $\mathit{sk}_{e,i}$ ([Definition 3](#def-derive)): the chain ends are
$p_{e,i}=\mathsf{chain}(P,e,i,\mathit{sk}_{e,i},0,3)$, and the leaf is

$$
\mathit{leaf}_e=\mathrm{Th}\bigl(P,\mathrm{ADRS}(1,e),\ p_{e,0}\mathbin{\Vert} p_{e,1}\mathbin{\Vert}\cdots\mathbin{\Vert} p_{e,71}\bigr) \qquad(\text{\texttt{Spec.wotsPk}}).
$$
