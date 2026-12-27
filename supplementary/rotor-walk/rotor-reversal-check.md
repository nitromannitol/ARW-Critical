# Check of *Reversing the exit lists of a rotor walk*

A second AI agent read the entire original source (SHA-256 `00ee2d157909ce581a802a90448d34ae54fd52548934e217d934e799260cf355`), checked the cited results and ran finite tests. The agent found the argument correct under its hypotheses and left the disk question open. No person has verified these conclusions. The Lean proof takes a different route and does not establish the limit-shape corollary.

The review below retains the agent’s verdicts and original line numbers. The published text clarifies the seven-arrow event, the reversed initial phase and the references for the two clocks. The computational section summarizes the agent’s runs.

## 1. Scope and conventions (lines 17–55)

**CORRECT.** The model in [Bou-Rabee and Peres (BP), §1.1 and Problem 3](https://arxiv.org/pdf/2608.23545#page=26) concerns the sites reached by one walk. There are two clocks, the number of completed circuits and the number of individual steps. A passage index records the first circuit by whose end a site has been reached. It can be zero. A circuit from $x$ contains $\deg(x)$ positive-time returns, regardless of the number of steps they take.

The first entry of each list is part of the data. For a cyclic successor $R_v$ and initial arrow $\rho_v$, the list of length $k=\deg(v)$ is
\[
  (R_v\rho_v,R_v^2\rho_v,\ldots,R_v^k\rho_v=\rho_v).
\]
The reversed list uses successor $R_v^{-1}$ and initial arrow $R_v\rho_v$. Its first exit is $\rho_v$. Reversing twice recovers the original list, even at degree one. Merely changing the direction of rotation with the same initial arrow generally gives the wrong order.

Every vertex has positive finite degree. Balls of finite graph radius are finite, so the connected graph is countable. The deterministic assumption requires complete boundary routings for **every** nonempty finite set for each of the two systems. No transience convention is needed. [BP (8), p. 9](https://arxiv.org/pdf/2608.23545#page=9) extends passage times on exceptional configurations. Here we work throughout on the common termination event.

### 1.1 Well-defined routing

**CORRECT** by [BP Lemmas 2.2–2.3, pp. 8–9](https://arxiv.org/pdf/2608.23545#page=8). A direct check also handles an infinite ambient graph. Take a complete routing with firing counts $u$. Before the first attempted excess firing by a second legal sequence, say at $v$, the latter has already fired $v$ exactly $u(v)$ times. It has fired every other vertex at most its completed count. Incoming contributions from each neighbor are nondecreasing in that neighbor's count because its exits follow a fixed sequence. The initial number of particles at $v$ plus the arrivals so far is therefore at most $u(v)$, since the complete routing leaves none there. The excess firing would be illegal. This bounds every legal prefix by the finite total $\sum_v u(v)$. Comparing complete routings in both orders gives equal counts, hence identical used prefixes and visited sets.

Take one particle per outgoing **cut edge**, allowing several particles at the same exterior site. Absorption implies that every visited exterior site fires. The new set is finite, contains the old set and includes all its neighbors. Starting with $A_0=S$, these properties persist under iteration. A site outside the new set has never been visited, so its original list is available next round. In particular
\[
  0\le H_S^L(v)\le d_G(S,v),\qquad
  A_n^L(S)=\{v:H_S^L(v)\le n\}.
\]
If a finite graph is all old, the empty routing is complete and the set stays fixed.

### 1.2 Link to the single walk

**CORRECT** by [BP Proposition 2.4](https://arxiv.org/pdf/2608.23545#page=9), using the edge and saturation bounds of BP Lemma 2.1, also [Florescu, Levine and Peres, Lemmas 2.1–2.4](https://lionellevine.github.io/range.pdf#page=5). Here is a check that avoids assuming the next circuit finishes.

* Start at the end of a circuit with old range $O$ and current position $x$. For the initial case take $O=\{x\}$. Up to completion of the next circuit a first repeated directed edge cannot start at $x$, which departs at most $\deg(x)$ times. At any other tail $v$ it would require $\deg(v)+1$ arrivals already, forcing an earlier repeated directed edge.
* Suppress the walk's firings in $O$. Count each step out of $O$ as the activation of its distinct initial boundary particle. Keeping unused particles waiting from the beginning makes every prefix of the exterior firings legal. By §1.1 the total number of exterior firings is bounded. There are at most $\sum_{v\in O}\deg(v)$ interior firings. Thus the next circuit finishes.
* At its end every incoming edge to $x$ has been used because the returns were distinct directed arrivals. Before this circuit, the rotors at all $v\in O\setminus\{x\}$ pointed along their most recent departures. Following them reaches $x$ since last departure times strictly increase until $x$. If every incoming edge to a vertex on this route has been used in the new circuit, its predecessor $v$ used the edge it pointed along at the start. That edge is the last of a full turn, so $v$ used every exit and, by balance of the closed walk, every incoming edge. Induction gives saturation throughout $O$.
* All cut particles were consequently used and absorbed. The projected routing is complete and has the same exterior range as the walk during that circuit. Induction proves the claimed singleton identification. The walk retains its rotors throughout.

These arguments also show that the termination hypothesis has genuine instances on finite graphs. No legal boundary sequence can be infinite there by the no-repeat argument below. The square-lattice case is checked in §5.

## 2. Edge accounting and Lemma 2 (lines 69–104)

### 2.1 Per-round balance

**CORRECT.** In one round with old set $O$ include the two artificial orientations of every edge internal to $O$ and the initial outgoing cut edges. Each old row is full. The first repeated directed edge, if any, would have exterior tail $v$. The first $\deg(v)$ exits there are all different. An additional exit requires at least $\deg(v)+1$ arrivals, **including** the initial cut particles. There are just $\deg(v)$ incoming directed edges, a contradiction to first repetition. This proves the bound even for legal prefixes.

There are exactly as many directed cut edges into $O$ as out of $O$ by undirectedness. Each particle is absorbed along a distinct incoming one. Thus they are all used, including those into each particular old vertex. With the artificial edges, each old vertex has $\deg(v)$ arrivals and exits. Every exterior vertex has as many exits as arrivals by completion. This proves vertexwise balance. The auxiliary internal edges need no chronological ordering.

### 2.2 Defects, prefixes and last exits

**CORRECT.** Fix the original $S$ and consider an oriented edge $v\to w$. If $h=H(v)>0$, the edge contributes $b(v,w)$ in round $h$. It contributes zero earlier and one in each subsequent round. At $h=0$ it contributes one every positive round, compatible with $b=0$. Hence the cumulative number through $n\ge h$ is
\[
  n-h+b(v,w)=n-d(v,w).
\]
For a fixed $v$, choose $n\ge\max_{u\in\{v\}\cup N(v)}H(u)$, possible by local finiteness. Sum the balance at $v$ over rounds and cancel $n\deg(v)$ on the two sides. This proves $\sum_w d(v,w)=\sum_w d(w,v)$ over neighbors, without any infinite summation. Each $d$ is an integer at least zero.

A newly visited vertex must fire before completion. Its row of ones is an initial segment of the original list, possibly the full row. Fix a sequential complete routing in each round. The last exit at $v\notin S$ reaches either an old vertex or a same-round vertex that must fire strictly later to route this arrival. Levels therefore never increase. On a positive constant level the last departure times strictly increase in a finite sequence, which cannot continue forever. Thus the successive last exits reach level zero. This also proves the lemma with the reversed lists and any nonempty finite starting set $T$.

## 3. Theorem 1, both directions (lines 57–67 and 106–137)

**CORRECT.** If $S\cap T\ne\varnothing$, both minima are zero, including when $S=T$. Assume disjointness. Write $H=H_S^L$, $K=H_T^{L^{\mathrm{rev}}}$ and use primes for the second routing. Form $F=d+d'$ on the **same orientation** of each edge. It is balanced as a sum of two balanced arrays.

1. **Local minimum.** Number the original row $1,\ldots,k$. If the two used lengths are $p,q$, the row of $b+b'$ is
   \[
   \mathbf 1_{\{j\le p\}}+\mathbf 1_{\{j\ge k-q+1\}}.
   \]
   For $p+q\le k$ its maximum is one if either segment is nonempty. The defined last entries $p$ and $k-q+1$ attain it. For $p+q>k$ the segments cover the row, and both last entries lie in the intersection, attaining two. The all-empty row is constant. Thus $F$ has row oscillation at most one, and each defined last exit minimizes its row. This covers equality, empty and full segments, and degree one.
2. **Attainment and finiteness.** There is at least one directed edge. The nonnegative integer values of $F$ have an attained minimum $m$. Let $U$ consist of tails of minimizing edges. On such an edge $H(v)+K(v)=m+b(v,w)+b'(v,w)\le m+2$, so $U$ lies in the finite set $A_{m+2}^L(S)$. In fact $d\le m$ there gives $H(v)\le m+1$.
3. **Closure.** On a cut pair $v\in U,w\notin U$, oscillation and integrality give $F(v,w)\le m+1\le F(w,v)$. Summing divergence over $U$ cancels all internal terms and yields
   \[
   0=\sum_{\substack{v\in U,\ w\notin U\\w\sim v}}\big(F(w,v)-F(v,w)\big).
   \]
   The sum is finite with nonnegative terms. Both values on every cut edge are $m+1$. No minimizing edge leaves $U$, also true if the cut is empty.
4. **Both boundary values.** Start anywhere in $U$ and use the first routing's last exits until reaching $S$, allowing zero steps. Each stays in $U$ by steps 1 and 3. Start again in $U$ and use the second routing's last exits to reach $T$. Lemma 2 proves both terminations. On $S$ the first prefix is empty and the second nonempty, giving row minimum $K-1$. Likewise on $T$ it is $H-1$. Every such row minimum is at least $m$ and some row of each set attains $m$. Therefore
   \[
   \min_{x\in S}K(x)=m+1=\min_{y\in T}H(y).
   \]

For every $n\ge0$ the equivalent threshold statement is
\[
 A_n^L(S)\cap T\ne\varnothing
 \quad\Longleftrightarrow\quad
 A_n^{L^{\mathrm{rev}}}(T)\cap S\ne\varnothing.
\]
Indeed, either hit bounds its minimum by $n$, hence bounds the other and gives the other hit. Replacing $L$ by its reversal is legitimate under the same hypotheses and proves the transposed statement with $L$ and $L^{\mathrm{rev}}$ interchanged. This concerns the **first** hit of a set, with no assertion about covering it or reversing the walk trajectory.

### Literature comparison (lines 65–67 and 208–212)

**CORRECT.** [Giacaglia, Levine, Propp and Zayas-Palmer, Theorem 2, pp. 3–4 and §4.4](https://lionellevine.github.io/local-global.pdf#page=4) uses a finite directed graph, a source, absorbing targets and repeated releases with retained rotors. The periodic word of target labels is reversed. The [journal record](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v19i1p5) agrees with the bibliographic identification. This is background only. No step above uses a hitting-word theorem. In particular no periodicity of the infinite walk was assumed.

## 4. Corollary 3 (lines 139–152)

**CORRECT.** With $T=\{y\}$, then with both sets singletons, Theorem 1 gives
\[
 H_S^L(y)=\min_{x\in S}\tau_{L^{\mathrm{rev}}}(y,x)
         =\min_{x\in S}\tau_L(x,y).
\]
Sublevel sets give the union identity for every $n$, including zero. In particular, for each finite nonempty $D$, $\Phi_L(D)$ is the union of the outgoing neighborhoods of its vertices in the stated graph. Iterating gives all endpoints of walks of length exactly $n$ from $S$. Self-loops permit padding every shorter walk, so the minimum index is the directed shortest-path distance. Each edge of the original graph gives arcs in both directions. Thus the distance is finite, bounded by $d_G$, positive off the diagonal and satisfies the directed triangle inequality. The reversed-list graph is the transpose, as seen at threshold one. Only finite unions in the domain of the map are asserted.

**Check against an erroneous strengthening.** On the path $0$–$1$–$2$ take $L_1=(0,2)$ and the forced leaf lists. From 0 the first circuit returns via 1 immediately, and the second reaches 2. From 2 the first circuit goes $2,1,0,1,2$. Thus the two values in the same system are 2 and 1. Reversing $L_1$ swaps them. The degree-two cyclic successor is its own inverse, so this also detects failure to change the initial phase. Even on the square lattice, prescribing the first exit at each of the four neighbors of 0 to point to 0 gives $\tau_L(0,(1,1))=2$ and $\tau_L((1,1),0)=1$ on the common termination event. The diagonal can be reached by the second circuit because it is a neighbor of the first range. Starting there instead, the first circuit visits a common neighbor whose first departure goes to 0.

## 5. The lattice inputs and Corollary 4 (lines 154–180)

[BP, arXiv:2608.23545v1](https://arxiv.org/abs/2608.23545v1) is the cited preprint. Its Theorem 1.1(ii) gives both Hausdorff limits for this law. The note needs the identification of the circuit limit with the passage unit ball as well. The [dependency audit](#dependency-audit) checks the relevant proofs and the hypotheses of the conditional propositions, including the square-lattice estimate. Here is the application.

### 5.1 Simultaneous termination and the law of reversal

**CORRECT.** Write $R$ for a clockwise quarter-turn. The calculation in §1 gives the counterclockwise mechanism with initial arrow $R\rho_v$ at each vertex. This is again a product of uniforms. The two environments are coupled and need no independence from each other.

For each fixed first directed edge, [BP Proposition 5.1](https://arxiv.org/pdf/2608.23545#page=16) bounds the probability of a live path reaching distance $r$ by $Ce^{-cr}$. An infinite live path is simple and leaves every finite ball, so the probability for that first edge is zero. There are countably many edges. By [BP Proposition 2.8](https://arxiv.org/pdf/2608.23545#page=11) this gives termination for every finite nonempty set simultaneously. Reflecting a counterclockwise environment turns it into a clockwise one in law and preserves the termination property for all sets. Intersecting the two probability-one events gives precisely the deterministic hypotheses. A complete finite routing can be witnessed by a finite sequence, and there are countably many finite sets. Thus these events are measurable.

### 5.2 The symmetry calculation

**CORRECT.** For a lattice isometry $g$, transport a list by applying $g$ to its vertex and to each neighbor in the given order. Transporting a legal routing step by step gives
\[
     \tau_{gL}(gx,gy)=\tau_L(x,y).
\]
For $Q\in O(2,\mathbb Z)$ with determinant $-1$, let $g_n(u)=Q(u-nz)$. Then $g_n(nz)=0$, $g_n(0)=-nQz$. Since $QR^{-1}Q^{-1}=R$, the law of $g_nL^{\mathrm{rev}}$ is the clockwise law. Translation merely reindexes the independent phases. Consequently
\[
 \tau_L(0,nz)=\tau_{L^{\mathrm{rev}}}(nz,0)
             =\tau_{g_n L^{\mathrm{rev}}}(0,-nQz)
             \ \stackrel{\mathrm{law}}{=}\ \tau_L(0,-nQz).
\]
The first two equalities are pointwise. Because the transformation depends on $n$, the last comparison uses the marginal law at each $n$. It requires neither a joint identity in $n$ nor reflection symmetry of individual samples.

For fixed integer $z$, divide by $n\ge1$. [BP Proposition 3.2, (18)–(19)](https://arxiv.org/pdf/2608.23545#page=12) gives convergence to deterministic values at $z$ and $-Qz$. Equal laws have equal limiting point masses, so $\mu(z)=\mu(-Qz)$. The case $z=0$ is immediate. Clockwise quarter-turns preserve the original law and give the corresponding equalities without list reversal, including $\mu(-u)=\mu(u)$. Thus $\mu(z)=\mu(Qz)$. Positive homogeneity extends these identities to rational vectors by clearing denominators. Continuity extends them to the plane. The signed permutation matrices are all eight orthogonal lattice symmetries, giving the asserted group. Half-turn symmetry also makes the positive subadditive homogeneous $\mu$ a norm, even though finite passage times may be asymmetric.

### 5.3 Both clocks

**CORRECT.** [BP Propositions 3.3–3.4 and the proof of Proposition 3.1(iii)](https://arxiv.org/pdf/2608.23545#page=13) apply after positivity and the passage-ball identity are supplied. The latter follows already from §1. The former follows from the lower-tail bound in BP (14) and the directional limits, checked in [the dependency audit](#dependency-audit). The resulting circuit limit is the compact convex body $B=\{u:\mu(u)\le1\}$ with nonempty interior. The inner and outer lattice inclusions in BP (22) give $|A_n|\sim |B|n^2$, where $|B|$ denotes area. Hausdorff convergence alone would not justify that count.

Every vertex has degree four. By §1.2 the circuit duration is between $4|A_n|$ and $4|A_{n+1}|$. Summation gives $T(n)\sim(4|B|/3)n^3$. For $T(n)\le t<T(n+1)$ the range lies between $A_n$ and $A_{n+1}$, and $nt^{-1/3}\to(3/(4|B|))^{1/3}$. Hence
\[
  n^{-1}A_n\longrightarrow B,\qquad
  t^{-1/3}R_t\longrightarrow \left(\frac{3}{4|B|}\right)^{1/3} B.
\]
The scalar is positive and deterministic. Every symmetry just proved for $\mu$ preserves both limits.

## 6. Live paths and the seven prescribed rotors (lines 182–197)

**CORRECT for the stated prescription.** [BP Lemma 2.7(i)](https://arxiv.org/pdf/2608.23545#page=10) is a necessity statement. To verify it, route one particle at a time and stop on the first arrival at a new $y$. In the completed routes and the current prefix, delete pairs of opposite traversals. This preserves the net inflow of one at $y$ and balance at all other exterior vertices. Following surviving edges backwards from $y$ must allow reaching the old set. Otherwise the finite set of vertices able to reach $y$ has strictly positive net inflow and no entering edge. Choose a simple path and start at its last old vertex. At each internal vertex the forward exit was used and the reverse of the incoming edge was unused, since its use would have cancelled that incoming edge. The prefix property gives the required order. This does not force all live paths to be followed.

At $i,1,-1$ the exits are respectively south, west, east. Each gives an immediate return. The excursion starting south follows
\[
  0,\ -i,\ -1-i,\ -1-2i,\ -2i,\ -i,\ 0.
\]
On the two departures from $-i$ the directions are west then north. The live test for the different path ending at $1-2i$ is as follows. Ranks start at one.

| Internal site | Exit order | Forward rank | Back rank |
|---|---|---:|---:|
| $-i$ | W N E S | 1 | 2 |
| $-1-i$ | S W N E | 1 | 4 |
| $-1-2i$ | E S W N | 1 | 4 |
| $-2i$ | N E S W | 2 | 4 |

The last vertex in the table fires only once. It sends the walker north and never uses the live eastward exit. Only the seven prescribed arrows and the origin are accessed. The origin's phase permutes the order of the four excursions, and their nonzero sites are disjoint between excursions. The first circuit misses $1-2i$. On the common termination event the second reaches it because it neighbors $-2i$.

Independence gives probability $4^{-7}$ for the seven-arrow cylinder. In fact the stated excursions determine all seven arrows by their first exits. The event that the displayed path is live and its endpoint missed by the first circuit is strictly larger. Keep the six prescriptions away from $i$, set $\rho(i)=N$ and set $\rho(1+i)=S$. Then the north excursion is $0,i,1+i,i,0$, with the rest unchanged. This disjoint cylinder has probability $4^{-8}$ and the very same path is live and missed. Thus even for this fixed path the broader event has probability at least $4^{-7}+4^{-8}$. The precise wording in the published copy rules out the unintended reading of line 197.

## 7. The exact remaining problem (lines 199–201)

**CORRECT reduction. Disk — UNDECIDED.** A disk invariant under the half-turn has center 0. If $B$ is that disk with radius $r>0$, then along each unit ray positive homogeneity puts its boundary at distance $1/\mu(u)=r$. Conversely, if $\mu(z)/\|z\|_2=c$ on the nonzero lattice vectors, positivity gives $c>0$. Clearing denominators and taking limits gives $\mu(u)=c\|u\|_2$ everywhere, hence a disk of radius $1/c$ with the corresponding time rescaling. A disproof would require, equivalently, two nonzero lattice vectors with unequal ratios.

The diamond from $\mu(u)=\|u\|_1$ has all the established symmetries. Even the closed lattice neighborhood map $S\mapsto S\cup\{y:y\sim x\text{ for some }x\in S\}$ preserves unions, is reciprocal with itself, and has this directed distance and limiting diamond. This illustrates the logical insufficiency of those properties alone, without claiming that the map describes the random rotor model. Agreement just on the axis and diagonal would also be insufficient. The norm
\[
 \max\left\{|u_1|,|u_2|,\frac{|u_1|+|u_2|}{\sqrt2}\right\}
\]
has ratio one at $(1,0)$ and $(1,1)$ but strictly less than one at $(2,1)$. The note proves neither full constancy nor a difference for the actual $\mu$. This is the missing content of [BP Problem 3, p. 26](https://arxiv.org/pdf/2608.23545#page=26).

## 8. Computational audit

The second agent reproduced the supplied singleton checks over cyclic shifts on three graphs and the union and walk tests on 1,000 seeded 14-vertex graphs.

An independent finite computation covered **1,094,623 ordered pairs of sets**. It used all nonempty subsets, including overlaps and equal pairs, for every permutation of the local lists on the graphs below. It compared two routing orders, checked counts and last exits, tested the transposed hitting thresholds in both directions and compared first-circuit distances with breadth-first search.

| Family | Labelled graphs used | Systems | Ordered nonempty set pairs | Disjoint pairs | Largest hit index |
|---|---:|---:|---:|---:|---:|
| All connected simple graphs on 2 vertices | 1 | 1 | 9 | 2 | 1 |
| All on 3 vertices | 4 | 14 | 686 | 168 | 2 |
| All on 4 vertices | 38 | 2,568 | 577,800 | 128,400 | 3 |
| One path on 7 vertices | 1 | 32 | 516,128 | 61,824 | 6 |
| **Total** | **44** | **2,615** | **1,094,623** | **190,394** | **6** |

All tests passed. The agent also checked prefix and suffix lengths for degrees 1 through 64, the live-path example at all four origin phases and 1,200 transport comparisons on a five-by-five torus. These tests cover finite instances only.

# Dependency audit

The second agent checked the following inputs from Bou-Rabee and Peres for the square-lattice corollary.

## 1. From a circuit to a path

* **BP Lemmas 2.2–2.3 and Proposition 2.4 — CORRECT.** See the main audit, §§1–2 above for the legal-prefix comparison, no-repeat bound and saturation argument. In a complete routing, “visited outside” and “actuated outside” coincide. The underlying circuit convention agrees with [BP (1) and Theorem 1.1](https://arxiv.org/pdf/2608.23545#page=2).
* **BP Propositions 2.5–2.6 — CORRECT in the required regime.** Monotonicity follows here from the proved finite-union property. It can also be checked directly without reversal. Given $S\subseteq T$, project a complete $S$ routing onto the exterior of $T$. Each departure leaving $T$ uses a distinct cut edge. Hold the other initial $T$ particles waiting, and the projection is a legal prefix in the sense of firing counts, hence bounded by a complete $T$ routing. This gives inclusion. Iterating inclusion gives the triangle inequality. In this note the directed graph also gives it directly, so there is no appeal to a shape theorem inside the proof of reciprocity.
* **[BP Lemma 2.7](https://arxiv.org/pdf/2608.23545#page=10) — CORRECT.** The net-flow argument in §6 of the main audit uses just a finite prefix, even if the whole routing is infinite. For a point first reached at index $j\ge1$, the resulting final live segment starts in the old set and otherwise avoids it. Concatenate to a path reaching the start at index at most $j-1$. The two paths meet only at their junction. When $j=1$ the whole path is live. For $j\ge2$ induction gives at most $j-2$ previous failures and at most one more at the junction. The trivial initial path has zero failures.
* **[BP Proposition 2.8](https://arxiv.org/pdf/2608.23545#page=11) — CORRECT.** If the boundary routing of some nonempty finite set has no completion, routing one particle at a time continues indefinitely. A finite region has only finitely many edges. The no-repeat bound therefore forces arbitrarily distant visits, hence arbitrarily long simple live paths from the finite boundary by the preceding argument. There are finitely many first edges and finitely many continuations at each step. Repeatedly retaining a continuation with descendants of unbounded length produces an infinite live path. Its exclusion gives termination simultaneously for every finite starting set. This implication needs neither an assumption of recurrence nor a separate change-of-start theorem.

## 2. The square-lattice probability input

**[BP Proposition 5.1, (29)](https://arxiv.org/pdf/2608.23545#page=16) — CORRECT and applicable.** Only the uniform clockwise square-lattice case is needed. The following checks concern the less immediate steps of its proof.

### 2.1 Local geometry and the independent comparison

**[BP Lemmas 5.2 and 5.3, pp. 17–20](https://arxiv.org/pdf/2608.23545#page=17) — CORRECT.**

* At a live turn with back rank $a$ and forward rank $b<a$, the intermediate dual sides have ranks $a-1,\ldots,b+1$, all in $\{2,3\}$. They join the right faces in order, with no step when $a=b+1$. Directed loops may be erased. At a vertex the two available sides are a uniformly chosen adjacent pair. Thus opposite sides are complements and the choices for the two axes are independent. A forward traversal of the pattern (32) starts with three counterclockwise sides of one square. A backwards traversal also starts with three such sides, this time around the other square. Neither is possible. Both directions matter for the undirected comparison.
* In the pivotal modification in BP (34), the block is a $21\times21$ vertex grid. The four deleted internal vertices of its selected pattern lie in two adjacent columns and three consecutive rows. To verify the two-connectivity assertion, a remaining interior vertex outside those columns has two disjoint vertical routes to the boundary, and one outside those rows has the two horizontal routes. The only survivors inside the rectangle are the two opposite end corners, each of which has two outward rays. These routes are disjoint except at their start. Deleting any one further vertex therefore leaves every survivor connected to the surviving boundary cycle or path. The two disjoint connectors required by the vertex form of Menger's theorem follow. The first and last block visits are distinct because a simple path uses the pivotal bond inside the block, and neither can be a chosen pattern vertex.
* After the modification there are at most two attachments to the outside, using the original entering and leaving edges when present. The path inside is a single chain through the selected pattern. Other selected patterns are far enough inside their own blocks to be unchanged. With this mark allowed the spliced simple path succeeds. With it forbidden any admissible connection would have to avoid the chain and would already work with the pivotal bond closed. This also handles an endpoint in the block. No mark is changed by the map. Only a bounded number of bonds change, with bounded preimage multiplicity and probability ratio uniformly for $p\in[1/4,3/4]$, including at either endpoint of the mark parameter.
* For a finite increasing event, differentiating separately in each coordinate gives its pivotal probability. Summing gives the two partial derivatives. The bounded number of bonds assigned to a block gives $\partial_p\theta\le C_0\partial_q\theta$. Along $(1/2-\epsilon u,u)$ the derivative is nonnegative when $C_0\epsilon<1$. This is the required direction of comparison with subcritical independent bonds. The union over $8r$ endpoints preserves exponential decay after reducing the exponential rate.

For the standard subcritical input BP (31), [Bollobás and Riordan, Theorem 8](https://arxiv.org/pdf/math/0410359#page=9) gives the needed $p_c\ge1/2$ for square-lattice bond percolation. [Duminil-Copin and Tassion, Theorem 1.1(3)](https://arxiv.org/pdf/1502.03050#page=2) gives exponential decay for finite-range bonds below criticality. Nearest-neighbor bonds are finite range, and reaching sup distance $r$ implies leaving the graph ball of radius $r-1$. Thus these checked statements suffice for the bound used here.

### 2.2 Exploration and dependence

**[BP Lemmas 5.4–5.6, pp. 20–23](https://arxiv.org/pdf/2608.23545#page=20) — CORRECT.** The relevant checks are as follows.

1. A test has visited tail and unvisited head. Each tail is processed for insertion once. A reverse test would have visited head. Thus no undirected bond is tested twice. A head deleted as enclosed cannot later belong to the infinite unvisited component, since the visited set only grows. At termination a directed open path to that infinite component would have a last exit from the visited set. Such an edge could neither have been deleted nor have failed its test. Conditional probabilities depend only on prior tests of the opposite side controlled by the same vertex, since the two axis choices there are independent.
2. For the separation in Lemma 5.5, thicken the finite first-visit tree slightly. On the counterclockwise boundary keep the positions of closed tests. Open tests replace the first active position by right, straight and left in this order. Thus closed positions precede active positions after deletions. In local coordinates let $E$ go north on the right side of its square. At a previously closed $W$ or $S$, and at $E$, draw the interior joining arc **just counterclockwise after** the corresponding outgoing ray at each tail. These sectors lie inside the square and contain no intervening lattice directions. The contour interval between the cuts includes $E$ and no other active position. The joining arc with the tree path separates this interval from its complement by the Jordan curve theorem. Active edges cannot cross either part. Since the head of $E$ still reaches infinity through unvisited sites, every other active head would be enclosed and already deleted. If both $W,S$ had closed, $W$ must have been tested first since its head is the tail of $S$. Applying the same separation when $S$ closed would end the exploration before $E$.
3. Just before a forced open edge only that test remains. The edge from the opposite closed edge's tail to the new head was previously available, since its tail was visited and its head remains accessible. It must have been tested closed. This eliminates the left turn after opening, and makes the straight continuation nonforced by the second assertion of Lemma 5.5. After two further forced right turns the next right points to the original tail. Thus at most two nonforced closures, each with conditional probability at least $1/2$, can terminate the search before three additional forced tests. The probability of termination before three more forced tests is therefore at least $1/4$. Iterating at successive groups of three gives the geometric bound. No independence of the stopping times is necessary.
4. For each interval between forced tests, condition only on its starting history. Fresh independent uniforms, one per untested bond, couple nonforced discoveries to a subset of independent fair open bonds. The single remaining edge at each forced time ensures that the discovery tree in the next interval has its own starting face as root. Its branches avoid the forbidden pattern. Hitting graph distance $s$ forces a sup-distance crossing of at least $\lceil s/2\rceil$. This gives the conditional tail (37) via the independent comparison.
5. To see explicitly why the random sum in [BP (38)](https://arxiv.org/pdf/2608.23545#page=23) has an exponential tail, set missing interval radii $D_j$ to zero. The conditional tails give a uniform conditional exponential moment $M<\infty$ at some $\lambda>0$. Successive conditioning bounds the moment of the sum of the first $k+1$ radii by $M^{k+1}$. If $K$ is the number of forced tests, the probability in (38) is at most
   \[
   \Pr(K>k)+e^{-\lambda(R-k)}M^{k+1}.
   \]
   Take $k=\lfloor aR\rfloor$ for a sufficiently small fixed $a>0$. Both terms decay exponentially. This avoids conditioning on the eventual value of $K$. Every discovered face is within the stated sum plus $K$ of the root. A bounded discovered set permits only finitely many tests. A finite complementary component also lies in any lattice ball enclosing the discovered set, since points outside have an outward ray. Finally the two right faces from a primal path reaching distance $R$ are at graph distance at least $R-O(1)$. This checks the last conversion back to a live-path bound.

## 3. From that estimate to nondegeneracy

**[BP Lemma 3.5 and Proposition 3.1(i)–(ii)](https://arxiv.org/pdf/2608.23545#page=14) — CORRECT for the required square-lattice application.** Proposition 5.1 alone directly excludes infinite live paths as explained in §5 of the main audit. For positivity one also needs paths with a small density of failures to be unlikely. The following independent check of that implication avoids any separate domination theorem or perturbation assumption.

Tile the lattice by disjoint $L\times L$ vertex blocks $Q_z$, with $Q_z^+$ the union of the nine blocks within index sup distance one. Let $C_z$ mean that some live path from $Q_z$ exits $Q_z^+$, stopped at its first exit. This depends only on arrows in $Q_z^+$ because the final vertex is not tested. The distance traversed is at least $L$ and there are at most $4L^2$ starting edges. Thus
\[
  \delta_L=\sup_z\Pr(C_z)\le 4L^2 Ce^{-cL}.
\]
Within any single residue class of $z$ modulo 3 in both coordinates, these events are mutually independent.

Fix $L$ so large that $8\delta_L^{1/18}<1$. Stop a simple path from $u$ when it first reaches graph distance $R$ and suppose it has at most $\eta R$ failed live tests. Here $R$ is large compared with this fixed $L$. Its endpoint differs from $u$ in at least one coordinate by at least $R/2$, so its block is at index sup distance at least $R/(2L)-1$ from the starting block. Follow the block trace until it first reaches index distance $m=\lfloor R/(4L)\rfloor$. Removing repetitions and loops leaves a nearest-neighbor block path of length at least $m$. Take the first $m$ steps. Every one of its $m+1$ distinct blocks is visited by the original path and the endpoint is outside each corresponding $Q_z^+$. For each selected block, a segment from a visit until the next exit of $Q_z^+$ witnesses $C_z$ unless it has an internal failure. Each failing vertex belongs to at most nine enlarged blocks. Thus at most $9\eta R$ selected blocks can lack $C_z$.

Take, for instance, $\eta=1/(100L)$. At least half the selected blocks have $C_z$. For each specified subset of at least half the blocks, one residue class contains at least $(m+1)/18$ of those indices. Independence in that class bounds the chance that all the specified events hold by $\delta_L^{(m+1)/18}$. Summing over at most $4^m$ block paths from the fixed initial block and $2^{m+1}$ subsets gives a bound tending exponentially to zero in $R$. This proves the needed uniform almost-live estimate, including any prescribed first edge.

By §1, if $\tau(x,y)\le \eta d_G(x,y)$ for different $x,y$, a path of this kind reaches distance $d_G(x,y)$ from $x$. We have verified [BP (14)](https://arxiv.org/pdf/2608.23545#page=11) for this law. In particular the verification does not presuppose a positive limiting norm.

## 4. The shape and the clock

**[BP Proposition 3.2](https://arxiv.org/pdf/2608.23545#page=12) — CORRECT.** For each nonzero lattice vector $z$ the array $\tau(mz,nz)$ is stationary in its two indices under common shifts, subadditive, and between zero and $(n-m)\|z\|_1$ for $n\ge m$. One can use BP's graph-distance extension on the null exceptional set. [Kingman, Theorem 5, p. 506](https://www.cmat.edu.uy/~lessa/tesis/Kingman.pdf#page=9) applies. Each nonzero translation of the iid lattice product is mixing, first on cylinders by eventual disjointness and then by approximation. Hence the invariant limit is constant. Alternatively, the triangle inequality in both directions gives
\[
 |\tau(x,y)-\tau(x',y')|\le\|x-x'\|_1+\|y-y'\|_1 .
\]
Shifting both ends a fixed amount costs a bounded error. Thus the limit is invariant under all lattice translations, which also gives determinism. Countability suffices for simultaneous directions and base points. Bounded convergence after dividing by $n$ gives convergence in mean.

Integer homogeneity follows by subsequences. Take expectations in the triangle inequality through $nz$ on the way to $n(z+w)$, use translation invariance on the second term and pass to limits to obtain subadditivity. This avoids taking a pointwise limit with a moving base point. The Lipschitz bound then gives a unique continuous homogeneous extension by rational scaling and density. For uniformity in BP (18), choose a finite net of unit directions of lattice vectors $z_j$. For any large $x$ use a nearest direction and round $\|x\|_2/\|z_j\|_2$ to $n$. The norm of $x-nz_j$ is bounded by the net mesh times $\|x\|_2$ plus a fixed rounding error. Apply the Lipschitz bounds for both $\tau$ and $\mu$, and the finitely many directional convergences. Let the mesh tend to zero. This proves the required uniform sublinear error.

For fixed $z\ne0$, a limit strictly below $\eta\|z\|_1$ would give probability tending to one in the lower-tail event of §3 along $nz$, contradicting the established decay. Hence $\mu(z)\ge\eta\|z\|_1$. Homogeneity and density give this bound on the plane, including a strictly positive minimum on the Euclidean unit circle.

**[BP Propositions 3.3 and 3.4](https://arxiv.org/pdf/2608.23545#page=13) — CORRECT.** Finiteness and the passage-ball identity have been checked. The linear lower bound makes the uniform sublinear error an arbitrarily small relative error away from the origin. The finitely many remaining sites are eventually all reached. This yields the two inclusions in (22), and lattice approximation of an interior contraction of the unit ball gives Hausdorff convergence. The body is convex by subadditivity, bounded by positivity, and contains a neighborhood of zero by the upper bound. Its boundary has area zero, for instance by enclosing it between arbitrarily close dilates. Lattice counting in the two inclusions therefore gives $\alpha=|B|$ and, by regularity of degree four, $\beta=4|B|$. Substitution into the duration bounds, summation and time inversion in §5.3 of the main audit give the stated positive scalar limit. There is no additional isotropy assumption.

**[BP Theorem 1.1(ii) and Problem 3](https://arxiv.org/pdf/2608.23545#page=3) — CORRECT.** The two Hausdorff limits refer to the same walk. [Problem 3](https://arxiv.org/pdf/2608.23545#page=26) asks for roundness. The passage function and the clock estimates identify the criterion for it but do not evaluate the directional ratios.
