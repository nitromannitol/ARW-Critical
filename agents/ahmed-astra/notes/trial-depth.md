# Local tests at the end of a path of bridges

Working arguments under the moment assumption in intrinsic.tex, with the moment exponent taken as large as needed before the dimension. This is not a proof of that assumption. Use the finite torus, killing probability $1/N$, and iid Bernoulli sleepers including at the origin. Write $P$ for the nearest-neighbor step, $D=2d$ and $H_s=\exp(s(P-I))$. One may kill on reaching an additional fixed set $F$ not containing the origin. In this case the endpoint in $F$ is recorded as the destination of a jump but is not visited. All references to jumps from a site include losses.

## Depth in the graph and time in the exploration

Use breadth-first processing by generations, with the seed arrival of generation zero. A jump from an arrival of generation $k$ is processed at generation $k+1$, even if it is lost. Let $a(x)$ be the number of bridges on the path from the seed to the block of a visited site $x$, and $b(x)$ the last generation of any arrival there or jump from there. Write $J_x$ for the number of jumps from $x$. For every fixed positive integer $m$, in sufficiently large dimension under a sufficiently high block moment, uniformly over $F$ and integers $h\ge1$,
$$
 \mathbb E\sum_{x:a(x)\le h}
 \left[(1+J_x)^m + (1+J_x)(1+b(x))^m/h^m\right]\le C_m h .                    \tag{1}
$$

For the ordinary test the ingredients are as follows. Let $B$ and $e$ count vertices and internal edges in the root block. All fixed moments needed for $1+B+e$ are bounded by the estimate of holes.tex, Section 2. Its proof for $e$ uses in addition the counting bound for connected sets and the exit time estimate for the walks in such a set, so the moment hypothesis need be made only on $B$. For example one can use $e\le100 B^5$ below the tail cutoff there and sum the exponentially decaying remainder with any fixed polynomial. The number of outgoing bridges is at most $1+B$.

An open list of $j$ pieces has mass $u_j\le C$ uniformly, using the open-list version of intrinsic.tex, Section 2, or notes/adaptive-lists.md. For an explicit bound, isolate the final piece. The preceding root at the final piece can be replaced by an immediate leaf, at cost at most $[(1-r)s]^{-1}$, $s$ the lone sleep probability. Its bridge depth is $j-1$, because it must be outside the earlier supports. Thus $u_j\le C\mathbb E L_{j-1}$ where $L_i$ is the number of vertices at depth $i$, and the constant includes the bounded mass of a single marked nonterminal piece. Use the level estimate of intrinsic.tex. Also $u_0=1$.

The ancestry through actual deliveries leading to a jump at $x$ can use only the blocks on the path to $x$, since each bridge points away from the root and cannot be crossed again. This ancestry never reuses an edge slot, so $1+b(x)\le 2+\sum_C(1+e_C)$ on that path. At depth $j$, the contribution to the first term of (1) is bounded by an open list of length $j$ followed by a terminal piece of mass bounded by $\mathbb E B(2+B+e)^m$. For the other term after multiplying by $h^m$, use
$$
 (2+\sum_C(1+e_C))^m\le C_m(j+1)^{m-1}\sum_C(1+e_C)^m .
$$
If the marked block is the terminal one, use its weighted moment again. At any other position, split the list at that nonterminal piece. On either side bound the open lists by their uniformly bounded masses, and at the chosen piece use its marked bridge mass weighted by $(1+e)^m$. This is at most $[(1-r)s]^{-1}\mathbb E(1+B)(1+e)^m$. These estimates drop disjointness only between the separated lists and marked pieces. They give $C_m(j+1)^m$ per level for the numerator.

With extra killing on $F$, every retained edge is retained in the test without that killing, on common stacks. Old nonbridges are still nonbridges and the path of the old graph still reaches each of its sites. In particular depth cannot increase after restoring the edges. Each old block lies inside its corresponding new block. The old blocks along the path to $x$ map to the blocks on the new path in order, with repetitions allowed. Indeed any new bridge separating their images and traversed by the path is an old bridge and is traversed once. Internal edges of merged old blocks are disjoint edge slots in the new block. Consequently the old path sum of $1+e_C$ is at most the new path sum of $B_C+e_C$. The latter obeys the very same moment estimate. This proves (1) without requiring the two chronological histories to be nested.

## Cost of rare events

For a finite set $A$, let $E_y$ be a test of the original iid data in $y+A$ with probability at most $\epsilon$. Another permitted case is a test during the actual exploration such that, conditional on the history up to first entry to $y+A$ before reading that site's data, the probability of $E_y$ is at most $\epsilon$. In either case suppose $0\in A$. Then
$$
 \mathbb E\sum_{x:a(x)\le h}(1+J_x)\mathbf 1_{E_x}
 \le C_\beta h\,\min(1,|A|\epsilon)^{1-\beta}
 \qquad(0<\beta<1),                                                        \tag{2}
$$
under a sufficiently high fixed moment. For destinations of proposed jumps rather than their sources one can enlarge $A$ by a unit ball to ensure it contains every possible source relative to the test center. In this version one may have to take a union over $D$ possible directions, or include them in the test at the source. The conditional hypothesis for the enlarged region follows for static tests, and for deviations of nonnegative supermartingales starting no earlier than that first entrance.

Indeed the sum over $y$ of probabilities of a first entrance by generation $q$ is at most $|A|\mathbb E R_q\le C |A|(1+q)$. No earlier arrival has read any data at these sites. On taking $q=\lceil h c^{-\beta/3}\rceil$ with $c=|A|\epsilon<1$, the expected number of these early centers passing the test is at most $C h c^{1-\beta/3}$. Use (1) and Hölder to insert $1+J_x$ at the early centers counted on the left of (2). Use (1) with the last generation to charge those with $b(x)>q$ at cost $C_m h (h/q)^m$. Choose $m\ge 6/\beta$. The case $c\ge1$ uses (1) alone, and the case $c=0$ is immediate. The bound for an unmarked root test is proportional to depth, not to the full susceptibility.


## Smoothing by repeated cuts

Use $U_j$ for the displacement measure of an open list of length $j$, and $U^F_j$ for its counterpart with the extra sinks. In the latter the root is prescribed and the law need not be translation invariant. Let $T_{\le l}$ count visits of bridge depth at most $l$ in the full trial, and put $U_{\le l}=\sum_{0\le j\le l}U_j$. We first claim the following bounds for $h\ge1$, uniformly also in the starting point.
$$
 \begin{split}
 \sum_{j=0}^{2h} U_j^F(x,\cdot)&\le (\delta+C T_{\le 2h}*M_0)(\cdot-x),\\
 T_{\le 2h}&\le U_{\le 2h}*b_0,\qquad
 U_{\le 2h}/h\le C \int_0^\infty H_a*K_{h,a}\,\exp(-c a/h)\,\frac{da}h
 \end{split}                                                               \tag{3}
$$
for nonnegative convolution kernels $M_0,b_0,K_{h,a}$ of mass bounded by a constant. For the first inequality isolate the last piece as for $u_j$. Summing preceding lists over lengths at each site costs at most a constant times its probability of being visited at the permitted depths with sinks. This is dominated by the analogous probability without the extra sinks, by the path observation in (1). At the last piece the measure of outgoing bridge endpoints is bounded by a constant times the mean displacement measure of *all* jumps from the full root block, including losses recorded with a proposed step, of bounded mass by the same moment estimates. Indeed the smaller block lies in the larger, and the departures use the same lists in order. This gives $M_0$. The second inequality follows by dropping just the disjointness between the open list and the terminal piece, so $b_0$ counts the sites of the full root block.

For the last inequality let $z=e^{-1/h}$ and $L(z)=\sum_{j\ge1} z^j M'_j$ be the connected coefficients for nonterminal lists as in intrinsic.tex, now with spatial displacements retained. They satisfy
$$
 \sum_{j\ge2} (\|M'_j\|_{1,6}+j\|M'_j\|_1)\le C/D,\quad
 M'_1=M\ge cP.
$$
These are the weighted estimates of holes.tex and intrinsic.tex. Both use grouped absolute bounds, hence the factors $z^j$ can be inserted. For $t_z=\sum_x L(z,x)$ we have $c\le t_z<1$ and $1-t_z\ge c/h$. In fact $1-t_1>0$, $t'_z=\sum M+O(1/D)$ and $z\ge e^{-1}$. Let $Q=M/\sum M$, so $Q\ge c_0 P$ for a fixed $c_0>0$. Then
$$
 \|L(z)-t_z Q\|_{1,6}\le C/D,\qquad
 \|(I-t_z Q)^{-1}(L(z)-t_z Q)\|_1=o(1).
$$
The latter follows by the zero-mass estimate from the smoothing section of holes.tex for an invariant kernel with zero mass. That proof is uniform for resolvent parameters in $[c,1)$. Hence the inverse of $I-L(z)$ is dominated by $(I-t_z Q)^{-1}$ convolved with a positive measure of bounded mass, by the geometric series with absolute values. The inverse is the length-weighted open-list sum by the cut expansion. It dominates $e^{-2}U_{\le 2h}$.

To justify the last display in (3) with a kernel depending on the integration variable, the simple heat part must be separated from the rest of the walk. The resolvent is an integral in time $v$ with damping $e^{-(1-t_z)v}$ of $H_{c_0 t_z v}$ convolved with the probability kernel of the remaining compound Poisson process at time $v$. One can always use the joint mixture, i.e.
$$
 \frac{U_{\le 2h}}h \le C \int_0^\infty H_a*K_{h,a}\ e^{-c a/h}\,\frac{da}h,
 \qquad K_{h,a}\ge0,\quad\|K_{h,a}\|_1\le C .                             \tag{4}
$$
The bound on the extra kernels is uniform in the heat time.

For $h\ge 2k$, an integer $k\ge1$, and any root, consider the expected measure of all jump destinations with source of bridge depth in $[h,2h]$. The same estimate applies to visits at those depths. It is bounded by $C_k h$ times a mixture of translates of the heat kernels, of bounded total mass, in which the mass with heat time below $a$ for $1\le a\le h$ is at most $C_k(a/h)^k$. The bound holds uniformly in the extra sinks and is by a translation-invariant kernel. To see this, split the open list into $k$ consecutive sections, using $k-1$ of its internal cuts. Each such list is counted at least $c_k h^{k-1}$ times. Drop all restrictions between sections and sum each section up to length $2h$, and drop the disjointness constraint with the terminal piece as well. Its displacement measure is bounded by $M_0$ for the jump assertion, and $b_0$ for the visit assertion. Apply (3)–(4) separately to the sections. Normalized by $h$, each section admits a mixture with at most $C a/h$ mass at heat times below $a$ for $1\le a\le h$. For $0<a<1$, the empty section represented by $\delta/h$ would not permit this bound. At that endpoint take the bound $C/h$ instead, resulting in $C_k((1+a)/h)^k$ for the mixture. Thus the assertion about $C_k(a/h)^k$ above is for $1\le a\le h$.

The *near* displacement in this estimate can additionally be restricted in terms of $h$. By summing the marked path estimates as in (1), the original displacement measure divided by $h$ has moment of order $m$ bounded by $C_m h^m$. A translation-invariant majorant with this bound can be made by using the full trial at depths $\le 2h$. Taking the smaller of this majorant and the heat majorant at each displacement gives both bounds, allowing a split into submeasures dominated by the individual heat mixture terms.

Finally one may include every jump of depth at least $2h$, regardless of upper depth. Cut a uniformly selected one of the last $h$ to $2h$ bridges before that jump, i.e. leave a suffix with between $h$ and $2h-1$ nonterminal pieces. The prefix ends at the entrance to this suffix, where we put a dummy leaf. This endpoint is outside all previous pieces, and the leaf is counted with its actual depth in the shortened trial. At fixed location and depth the prefix measure is at most $[(1-r)s]^{-1}$ times the probability of that depth and visit in the original trial **with** the extra sinks. Sum the prefix lengths and use the preceding mixture for the suffix, dropping avoidance across the cut. After division by $h$ the full measure is bounded by
$$
 C_k\, T_F * \int H_a(\cdot-y)\,d\nu_h(a,y),\qquad
 \nu_h(\{a\le l\})\le C_k \min(1,((1+l)/h)^k).
                                                                            \tag{5}
$$
Here $T_F$ is the actual mean visit measure from the prescribed root with absorption at $F$. The measure $\nu_h$ can be chosen independent of $F$ and of that root. The mixture includes the case of a zero heat time. No independence between prefix and suffix in the actual trial is asserted.

