# transient-plane-graphs: check of the whole proof and referee report

This check was written by an AI model. No person has checked the proof. The text [transient-plane-graphs.tex](transient-plane-graphs.tex), SHA-256 `fb5cd4c975b8792c9521facb3c2f77f3afc3ec889691aace08afc6322eba57db`, was put together by script from two texts. The merged text as a whole was compared with its sources and was not checked again.

| In this text | Checked source, SHA-256 | The same source as published before, SHA-256 |
|---|---|---|
| Sections 1-5 | `cd4c968fc509043e9e4fc82d499b2445000ed5a882513d507a45031ba90065ab` | `fef44affc4c0039e2de8cce27d1eab182d749dd58582be5c83e032b0a61a6640` |
| Sections 6-10 | `375a1604894df741c98c69dee5cbdd210fc0a4e8112050400d85eaeb2e74a112` | `ea2a71bbe56c87212b6cf7e01af6db3eb50849fff2cfbd2ff6329d5d349bcaab` |

The checks state no checksum; the records of the run list the checksums in the second column for the sources that were checked, which were not edited after the checks. The published files differed from them only by three comment lines at the top, the label on every page, the notice on page 1 and the section "Provenance of this text".

What differs from the checked sources in this text: the two are one text with one preamble, title page, notice, bibliography and section on provenance; the abstract is that of the first text with one sentence added about the second; the second text stands under the heading "A three-connected example"; its references to the first text ("the main note", its file name, "supplement") point to sections and statements of this text; three section labels were added for these references; and the paper of Bou-Rabee and Peres, cited in the first source as a supplied manuscript, is cited in its posted version, arXiv:2608.23545v1. No statement and no proof was changed.

Below, Part 1 is the own check of the agent that wrote the two sources and Part 2 is a referee report by a separate AI agent; both cover both sources, and they are given once. Line numbers in them refer to the checked sources. To find a line in [transient-plane-graphs.tex](transient-plane-graphs.tex), add 16 for Sections 1-5 and add 321 for Sections 6-10 (lines of the two bodies only). What the checks call the supplement, and its section 4, are Sections 6-10 and Section 10 here. In the text below, names of files that are not in this repository are plain words, and the names of the two source files are section numbers. Nothing else was changed.

**Part 1: check of the whole proof**

# Whole-proof check of the harmonic counterexample

I checked the complete argument in Sections 1-5 (Theorem 1 and Lemma 2) against the active goal, the definitions in the supplied paper and the finite tests below. The verdict is **pass**. The proof is analytic and does not depend on a computation.

## 1. Scope

The target permits a disproof on one graph in the stated class. The supplied source of that paper assumes simple undirected graphs, a connected locally finite graph, and a rank-two group of translations with finitely many vertex orbits. Its problem *Other planar lattices* requires the unweighted barycenter condition. The cyclic order must be the one in the actual drawing. No assumption requires vertex transitivity, unit edge lengths, a triangular face structure or minimum degree three. The uniform-subdivisions discussion in a supplied progress note also explicitly treats collinear degree-two subdivisions as admissible in harmonic drawings.

The example uses fixed finite \(M=2^{36}\) and \(L=34\). There is no limiting graph. The conclusion is stronger than the failure of almost-sure recurrence on this example. The particular undecorated triangular and square lattices in the question are separate cases for which this argument gives no verdict.

## 2. Geometry and rotor order

* There are \(K-1=2L+M\) new vertices in each open square, plus one grid vertex per period. The four grid edges ensure connectivity of the old vertices. All new vertices lie on a path between old vertices. No edge of that path is a grid edge or a spoke. Each spoke goes to a distinct internal vertex. Degrees at the new vertices are two or three, and the grid degree is finite. Translates meet only along the old grid. This gives a simple connected, locally finite graph with the required finite quotient.
* The sequence \(a_i\) has first difference one at the start and nondecreasing positive differences. This follows by simultaneous induction on positivity and the difference equation. Hence \(a_K>0\), both interior coordinate fractions have absolute value strictly between zero and one, and the path has the two correct endpoints. Even though some edges are very short, no two consecutive points coincide. There are finitely many edge lengths modulo translations.
* Relative to \(v\), each consecutive pair of radius vectors has strictly negative determinant. Indeed \(a_{K-i}a_{i+1}>a_{K-i-1}a_i\). All these vectors lie in the same closed quadrant, so this means strict clockwise ordering. Each open path segment lies in its own open angular sector. No spoke crosses such a sector, and distinct spokes have only their common endpoint in common. Degree-two subdivisions produce consecutive collinear segments that meet at a single endpoint. All added open edges are in the open square.
* The degree sequence is symmetric since \(K-(L+1)=L+M\). Thus the recurrence works for the reversed first coordinate as well as for the second coordinate. At degree two it makes the point a midpoint. At degree three it adds the neighbor \(v\) to the two path neighbors. As a separate check of equilibrium at a grid site, the scalar identity
  \[
   \sum_{i\in I} a_i
    =\sum_{i=1}^{K-1}(a_{i+1}-2a_i+a_{i-1})
    =a_K-a_{K-1}-1
  \]
  shows that the spoke vectors add to \((-s,s)/a_K\) for \(s=a_K-a_{K-1}-1\). The two path-edge displacements in the other squares are \((a_K-a_{K-1},1)/a_K\) and \((-1,a_{K-1}-a_K)/a_K\). They exactly cancel the spokes. This verifies independently the argument summing the forces at the three corners.
* Starting at north the complete clockwise order at a grid site is north, a northeast path edge, east, south, a southwest path edge, west, then the \(M\) spokes. There is no additional edge in the northwest quadrant. With advance before move, the displayed west state and all \(M\) spoke states put north first among ordinary departures. The possible first ordinary directions have multiplicities \(M+1,2,1,2\) in north, east, south, west order. This explains the probability \(5/(M+6)\) directly under independent uniform initial rotors. No conditioning on the walk is used.

## 3. Stopping, repeated edges and projection

If the first circuit finishes then the start has made exactly its degree in departures. Otherwise every finite prefix has at most that many departures there. If the first repeated directed edge came from any other vertex, the required number of previous arrivals there would exceed its indegree before any directed edge had yet repeated. The incoming edge at the end of a finite circuit is included in this reasoning. An undirected edge may have been used in both directions.

A finite circuit contains a first ordinary departure from the start and a subsequent return. Stopping on the first such return and retaining the entire history gives a balanced directed edge set with \(k(o)=1\). This rule does not require the first step to be ordinary, the returning edge to be ordinary, or the first excursion to reach any other grid site. Discarding earlier excursions could invalidate an initial phase assertion.

On a link, let \(f_i,g_i\) be the indicators of the two orientations of edge \(i\) in path order. At an internal degree-two site the equation \(f_i+g_{i+1}=g_i+f_{i+1}\) forces constant \(f_i-g_i\). If this is one, all pairs equal \((1,0)\). If it is minus one they all equal \((0,1)\). In either case the only departure at each internal vertex must be its first. Balanced uses of part or all of a link are allowed when the current is zero. The implication to rotor agreement is one-way, as required.

After identifying every internal point with the southeast corner of its own square, all spokes and internal path edges become loops. Only the two terminal path edges and the original grid edges can connect different images. Pairs of opposite traversals of a terminal edge cancel without affecting balance. The two ends go to distinct nearest neighbors. For each extra arc one endpoint is the southeast corner of the square whose link supplied it, even when the arc points *toward* that corner. Ordinary traversals are counted separately throughout. Assuming the contracted sequence is itself a rotor walk would be unjustified. The proof requires only balance and the order of the ordinary departures at their original tails.

## 4. Component identity, including a second derivation

With \(D\) containing both endpoints of every extra arc, a vertex of \(Z\) has zero outdegree and hence zero indegree. A vertex of \(H\) has four ordinary departures and no extra incidence, so exactly four ordinary arrivals are required. Each of its four distinct neighbors sends one such arrival by the no-repeat bound. In particular \(H\) and \(Z\) cannot be grid neighbors. Every nearest-neighbor pair in \(P\cup D\) belongs to a single component for the chosen eight-neighbor adjacency. Consequently the only traversals crossing \(U\) are ordinary pairs, one of each orientation, between \(H\) and \(U\). The internal arcs in \(U\) are balanced. Their sum of displacements vanishes. The remaining sum is precisely the sum of inward unit normals in (2) of the proof.

I checked the last cancellation independently by taking differences on the original grid. Put \(g=\mathbf 1_H\). On oriented nearest-neighbor edges define
\[
 w(x,y)=(g(y)-g(x))\,\mathbf 1_{\{\text{one endpoint in }U,\ \text{the other in }H\}} .
\]
On any elementary square all edges where \(g\) changes have their non-\(H\) endpoints in \(P\cup D\). Those endpoints lie in a single component because the four corners have pairwise maximum-coordinate distance at most one. Thus around that face \(w\) is either the full difference of \(g\) or zero throughout. Its circulation is zero in both cases. Summing these zero circulations along a horizontal strip one face high shows that the sums of \(w\) on eastward edges in consecutive rows agree. There are only finitely many nonzero edges, so all row sums vanish. The same argument applies to northward edges in columns. The two totals are the two coordinates in (2). This works for holes, distinct components of \(H\) and diagonal contacts without selecting contours.

## 5. Costs and probability

The ordinary north, east, south and west displacements have coordinate sums \(1,1,-1,-1\). Favorable partial prefixes therefore contribute at least one, and every partial prefix contributes at least minus two. Ordinary full and empty prefixes give zero even if they occur at endpoints of extra arcs. Writing \(s=|U\cap P|\) and counting all unfavorable phases in \(U\) by \(b\) gives a lower bound \(s-3b\). Each of the \(\ell\) extra arcs contributes at least minus one. Cancellation gives \(s\le3b+\ell\). Every site of \(U\setminus P\) is an endpoint of an extra arc whose other endpoint also lies in \(U\). This gives \(n=|U|\le s+2\ell\le3(b+\ell)\).

Every extra arc charges a different link event in a square indexed by a site of \(U\). For a deterministic set of \(n\) sites the \(n\) grid tests and \(2n\) link tests involve disjoint variables. Even when squares have grid corners in common the links use only interior degree-two variables. A link test has probability \(2/2^L\). The test bound \(2^{-33}\) follows also for a grid test since \(5<8\). The probability that at least \(n/3\) of the \(3n\) tests hold is bounded by \(2^{3n}2^{-33n/3}=2^{-8n}\), including nonintegral thresholds by rounding up. The random set \(U\) is never used as conditioning.

For each connected rooted set there exists an eight-neighbor walk of length \(2(n-1)\) visiting exactly the set, by traversing a spanning tree. Its visited set is determined by its step word, so the number of sets is at most \(64^{n-1}\), also for \(n=1\). The series starts at \(1/256\) and has ratio \(1/4\), giving \(1/192\). This bounds the probability of a **finite first circuit**, a different event from a single positive return. On its complement no directed edge ever repeats and every vertex has finitely many visits.

## 6. From positive probability to probability one

I rechecked the signs in the comparison used to change the start. For an infinite transient walk from \(y\), arrivals at \(z\) equal departures minus \(\mathbf 1_{\{z=y\}}\). For any finite closed prefix from another start, arrivals equal departures. Both walks are initialized from the same rotors. On \(Q=\{c>u\}\), the excess in arrivals is therefore \(\sum_Q(c-u)+\mathbf 1_{\{y\in Q\}}\). Comparing the two departure lists at each tail bounds this excess above by \(\sum_Q(c-u)\). Only finitely many tails can send into the finite set \(Q\), by local finiteness. Thus \(c(y)\le u(y)\) for every such closed prefix. A recurrent walk would violate this at a sufficiently late return. Infinite visits to one site imply infinite visits to all by periodic service and connectedness, so the dichotomy is exhaustive. This agrees with Angel and Holroyd, Theorem 1, in the supplied reference.

For the invariant transience event \(T\), the finite-time approximation in the text follows by the two monotone limits in the stated order. The ball of any finite time radius is finite. Translation by a sufficiently large grid vector separates the two finite sets of rotor variables. Their events have equal probabilities and are independent, since the product law is preserved by translations even with different degrees in different orbits. Their intersection approximates \(T\) with error at most twice the original error. Hence \(\mathbb P(T)=\mathbb P(T)^2\). The earlier positive lower bound for \(\mathbb P(T)\) rules out zero. The deterministic comparison applies simultaneously to all starts.

## 7. Finite tests as cross-checks

I ran two further scripts, which are not in this repository.

The first script checks the geometry, order, incidences and forces with integer coordinates multiplied by \(a_K\) for 74 choices of \(M,L\). For the smaller example \(M=16384,L=25\) from the supplement, it also verifies the exact coordinates, all consecutive ray determinants and all vertex equations using a common denominator with 22,758 bits. It enumerates balanced edge states and consistent first directions on links with one through nine internal vertices. Exactly one state per sign has nonzero net current at each length. It also checks the inward normal identity on the outer-neighbor components of all \(65{,}536\) subsets of a four-by-four grid, including 41,678 sets with fourfold contacts. Finally it checks the geometric series with exact fractions.

The second script branches only on newly used rotor schedules and checks each qualifying closed prefix through eight steps for \((M,L)=(1,1),(2,2),(3,1)\). Among 2,167 such prefixes there are 311 with an earlier return and 809 with an extra arc. On 793 prefixes the ordinary grid displacement on its own is nonzero, an explicit reason to keep the extra currents. To exercise saturation, the script also verifies two legal prefixes on the \(M=16384,L=25\) graph. Each uses all four ordinary departures at the east neighbor of the start. In the first case that site is in \(H\). In the second it has a nonzero current through its north link and belongs to \(D\). These tests probe possible errors in the deterministic implications. No simulation or extrapolation enters the theorem.

## 8. Check of the separate three-connected construction

I also checked the strengthened theorem and the smaller examples in Sections 6-10. This supplement only uses the main proof through the stated closed-prefix properties, Lemma 2, the connected-set bound and the final zero-one argument. **Verdict for the supplement is pass.**

### Graph and connectivity

There are \(M+4d\) new vertices per square. At a fan endpoint \(U\) there are three neighbors, namely the corner \(v\), the next fan vertex \(V\) and the last vertex \(x_d\) on the rail. At \(V\) there are four, including the next fan vertex \(R\) and \(y_d\). The two ends are separate since \(M\ge4\). Each vertex of a rung has two rail neighbors and one rung neighbor, including on the first rung where the two rails share \(C\). The original grid remains. Its vertices have four old edges, \(M\) spokes and two pairs of rail edges from the other two squares. There is no repeated edge. The graph is connected and the quotient finite.

After at most two vertex deletions the surviving grid is connected by the ray argument in the supplement. From a surviving fan vertex the two path directions and the spoke give three paths to distinct grid vertices with no further vertex shared. For a rung vertex the three paths consist of the downward rail to \(C\), an upward route to \(U\) then \(v\), and an upward route to \(V\) then the opposite corner. Exactly one upward route begins by changing rails on the starting rung. The route through \(V\) leaves the fan in the direction away from \(U\), avoiding that vertex altogether. These are disjoint away from their common start, so two deleted vertices cannot block all three. This verifies three-vertex-connectivity even when both deletions are in one square.

### Harmonicity and planarity

With \(x_i=m_i+D_i,\ y_i=m_i-D_i\), the unweighted equations for the two vertices of rung \(i\) are equivalent to
\[
 2m_i=m_{i-1}+m_{i+1},\qquad 4D_i=D_{i-1}+D_{i+1}.
\]
The proposed formulas have \(D_0=0\) and \(D_{d+1}=(U-V)/2\). Since \(b_{i+1}-2b_i+b_{i-1}=2b_i>0\) for internal indices, the means of the first \(i\) successive differences increase strictly with \(i\). This gives \(b_i/i<b_{d+1}/(d+1)\). Thus each rung endpoint has three strictly positive barycentric coefficients \(1-t_i,(t_i+r_i)/2,(t_i-r_i)/2\) in some order. The two endpoints are distinct, and interpolation gives disjoint sides between successive levels except at the single common tip. This proves the claim for every nondegenerate end triangle.

At the last level \(1-t_d=a\) and the coefficient of \(V\) in \(x_d\) is \(c-1\). Adding the actual edge \(UV\) gives effective coefficients \(a,c\) at \(U\), as in the supplement. The formula for \(U\) is a strict convex combination of \(v,C,V\). Substituting \(U-V=((v-V)+a(C-V))/(1+a+c)\) into the equation at \(V\) gives weights \(h,ah,1\) to \(v,C,R\), respectively. No conductance was inserted into the original graph.

The reduced path problem has positive weights and a spoke at every internal vertex. A positive interior maximum or negative minimum for zero data is impossible because of the spoke to zero. Hence the finite square linear system is invertible. With either of the given coordinate boundary values, negativity is excluded by the same argument. A zero internal coordinate would propagate along the path to the endpoint with coordinate one. Thus the right side of the weighted difference equation is strictly positive. The last weighted difference is negative in the west coordinate and the first positive in the north coordinate. Monotonicity gives the asserted signs everywhere and proves that the end triangles \(vCV\) are nondegenerate.

Inserting \(U\) strictly inside \(vCV\) leaves \(CUV\) free for the ladder. The two end regions meet only at \(v\) and neither intersects the interiors of the remaining fan sectors. The construction removes the auxiliary edges \(CV,CU\). All actual added open edges lie in their open grid square. The force sum over the three corners cancels because the rung and fan equations just verified are the original unweighted ones. The old vertices are in equilibrium by translation, exactly as in Section 2 of the main proof. This verifies the geometric order of the spokes, with the two other pairs of edges in the northeast and southwest sectors.

### Rung test and weighted probability bound

Balance summed over the two vertices of a rung cancels the rung edge. Each of the two rail edges on a cut has net current in \(\{-1,0,1\}\). If both first departures at a rung point to the previous level, each incoming use from that level forces the reverse use by the time the prefix closes. The sign restriction is valid even if the reverse use occurred earlier. The following cut gives the reverse sign restriction when both first departures point to the next level. The two patterns on a given rung are mutually exclusive. The proof only multiplies probabilities across *distinct* rungs. The chance of missing a specified pattern on all \(d\) rungs is \((8/9)^d\). A union bound over signs costs a factor of two. Since \(2\cdot 8^6=524288<531441=9^6\), the resulting probability at \(d=270\) is less than \(2^{-44}\).

After projection, the two incident rail edges at \(C\) supply the same endpoints for every unit of the net current. A single active ladder adds at most two sites and contributes at worst minus two to the coordinate sum. Both its projected endpoints are put in the component whenever one is in it. Unmarked full sites and empty sites therefore have exactly the properties needed in Lemma 2. This verifies the bound \(n\le3b+4q\), with \(q\) counting ladders, even when one ladder carries two units. A fixed choice of \(b\) grid events and \(q\) ladder events uses disjoint rotors and costs at most \(2^{-11(3b+4q)}\). The southeast corners of the selected ladders lie in the component. The union over choices is therefore legitimate with the same \(3n\) potential events as before, and the same \(1/192\) bound follows at the original parameters.

### Smaller parameters and range

When \(M=2^{14}\), the respective outer connections with \(L=25\) and \(d=150\) give event probabilities at most \(2^{-24}\). For the first ordinary directions \(N,E,S,W\), the minimum coordinate increments over nonempty proper prefixes are \(1,-1,-2,-1\). This verifies \(Y=0,2,3,2\). The number of rotor states giving the first direction \(S\) is one and the total giving \(E\) or \(W\) is at most six. Therefore
\[
 {\mathbb E}\,16^{Y-1}\le
 \frac{1+(6\cdot256+4096)/16384}{16}=\frac{43}{512}.
\]
The nonnegative losses \(Y\) may be summed over the full component. The count \(J_v\) supplies at most two tests per vertex and is independent of \(Y_v\). Each test contributes a factor at most \(1+(16^4-1)2^{-24}<1+2^{-8}\) to the moment. The resulting factor per site is strictly below \(1/11\).

For the tree count use the induced eight-neighbor graph on the given set. In a breadth-first tree, a child two levels below its grandparent cannot be at maximum-coordinate distance at most one from that grandparent. After a step east the possibilities are east and the two adjoining diagonals. After a step northeast the five directions listed in the supplement are exactly the possibilities. Symmetry covers all other directions. Counting by direction slots gives the two recursions with no factorial for the children. One may first truncate height to zero, with weight \(1/11\) for one vertex. The inductive upper bounds follow from
\[
 \frac{(1+1/5)(1+1/3)^2}{11}=\frac{32}{165}<\frac15,\qquad
 \frac{(1+1/5)^2(1+1/3)^3}{11}=\frac{256}{825}<\frac13 .
\]
Ignoring collisions can only add trees. Starting from the fixed root, a tree with all directions specified recovers the set uniquely. Increasing the cutoff gives the total bound \((8/5)^4/11=4096/6875<1\). The smaller examples need only this bound for positive escape probability.

Finally a transient trajectory has finitely many returns to its starting point, so it has finitely many completed circuits. After the end of the last one, or after time zero if none was completed, the no-repeat argument applies to the entire remaining trajectory with its then current rotors. If this portion starts at time \(T\), its first \(t-T\) departures involve at least \((t-T)/\Delta\) distinct tails. This proves the stated lower bound for the range and uses no estimate of the random \(T\).

I ran a further script, which is not in this repository, for an additional check. It solves the unweighted equations directly with rational arithmetic for 25 small choices of parameters, verifies the displayed formulas, tests intersections and checks connectivity to the corners after every pair of deletions in the added network. It also enumerates all balanced local rung states with both rail directions, both rung directions and all departure orders. The 640 admissible states have counts \(8,128,368,128,8\) by net current from \(-2\) to \(2\), and all obey the two sign tests. The script checks the event inequalities, the moments, and all eight directions in the smaller tree estimate using exact arithmetic.

---

**Part 2: referee report**

# Referee report on harmonic plane rotor walks

| Manuscript | Verdict |
|---|---|
| Main proof (Sections 1-5), Theorem 1 | **PROVED** |
| Supplement (Sections 6-10), including §4 | **PROVED** |

Both examples disprove the proposed general recurrence statement. For each graph, almost every initial configuration gives transience from **every** start simultaneously. The supplement also establishes three-vertex-connectivity, minimum degree three, the smaller parameter choices and the stated lower bound on linear range. I found no fatal or serious error. The main abstract should specify a **closed prefix**. I give an example showing why below.

## Scope and conventions

I used the brief, line 23, and the following passages of Bou-Rabee and Peres (BP), source and PDF.

- Lines 190–245, §1.1, pp. 1–2, give the graph, dynamics, range, recurrence, circuit times, periodicity and initial law. The graph is simple, undirected, connected and locally finite. The rotor advances **before** the move. The law takes independent choices, each uniform among the outgoing edges at its vertex. Both constructions use this law despite the varying degrees. The first scheduled edge is also uniform by cyclic permutation. The square order is $N,E,S,W$. A circuit ends at the $\deg(o)$-th positive return from its beginning.
- Recurrence means that every vertex is visited infinitely often. Infinite visits to one vertex force infinite visits to every neighbor by cycling, hence to the entire connected graph. Thus BP's complementary definition of transience is equivalent to finite visits at every vertex.
- Lines 2488–2502, §7, Problem 1, p. 25, propose extending Theorem 1.1 to harmonic plane embeddings. Part (i) of that theorem is recurrence. Its maximum-degree-three hypothesis for one of the proved cases does not constrain the proposed extension. The progress note, lines 86–120, §1, Corollary 1.2 and following paragraphs, p. 2, explicitly discusses degree-two subdivisions as harmonic examples and identifies faithful periodic straight-line embeddings with geometric order as the intended class. Opposite rays at a degree-two midpoint give a unique cyclic order. The corollary requires subdividing **every** edge uniformly for its recurrence criterion. Here ordinary grid edges and spokes remain intact.

The constructions meet these requirements as checked below. They leave open the separate questions about the undecorated triangular lattice and the square lattice with order $N,S,E,W$.

## Main proof

Line numbers in this section refer to Sections 1-5.

### Drawing and rotor order, lines 29–157

In each unit square with southeast corner $v$, the path from $v+W$ to $v+N$ has $K-1=2L+M$ private vertices. The sets of $L$ internal link vertices are disjoint and exclude all spoke ends. The retained grid and attached paths give connectivity, with no loops or duplicate edges. Integer translations preserve the construction and give $K$ vertex orbits including the grid. Finite cells and finite degrees give local finiteness both geometrically and graph-theoretically.

The differences of $a_i$ start at one and increase weakly by $(d_i-2)a_i$, so $a_K>0$ and both endpoint formulas are correct. In the $W,N$ basis about $v$ the coordinates are $a_{K-i}/a_K,a_i/a_K$. Both lie in $(0,1)$ at internal vertices. The first strictly decreases and the second strictly increases. This orders distinct rays clockwise from west to north. Each open path edge stays strictly in its own intervening sector. Thus no edge passes through a third vertex or crosses or overlaps another edge, including at the joins between cells.

Reflection $i\mapsto K-i$ preserves $I$, so both coordinates satisfy the same recurrence. It gives the midpoint equation off $I$ and the three-neighbor mean on $I$, since $v$ has relative coordinate zero. For the added edges in one cell, summing outgoing vectors at all endpoints gives zero pairwise. The internal sums vanish individually. The three remaining corner sums therefore cancel. A given grid vertex receives exactly those three sums by translation, plus the zero sum of its grid edges. This proves unweighted harmonicity also at the grid vertices.

There are $M$ spokes clockwise from $W$ to $N$, one added edge in the northeast quadrant and one in the southwest quadrant. Hence the degree is $M+6$. Exactly $M+1$ initial positions, west and the spokes, give ordinary schedule $N,E,S,W$ upon skipping added edges. This verifies $P(B_v)=5/(M+6)$.

### Closed prefix and projection, lines 159–198

At the first directed repetition the tail makes departure number $\deg(x)+1$. The start cannot do that within the circuit. Any other tail must have received that many arrivals already, repeating an incoming edge earlier. The argument applies even to an infinite circuit. A finite circuit uses every exit at the start. Stopping at the first return after its first ordinary departure, retaining all earlier steps, gives $k(o)=1$, $0\le k\le4$, and balance at every vertex.

At each degree-two vertex balance equates the signed counts on consecutive edges. Each orientation occurs at most once, so a nonzero common current forces one forward traversal and zero backward traversals on every edge in the current direction. Each internal vertex then makes exactly one departure, necessarily its first. The two possible common directions have total probability $2(1/2)^L$.

Identifying the internal vertices with $v$ sums their balances into its balance. Only the edge at the other grid corner of each link can survive as a nonloop added edge. Deleting loops and cancelling opposite traversals within that link preserve balance and leave exactly the indicated signed unit arc or none. Ordinary traversals retain their own multiplicities and local schedule. No projected walk with a rotor rule is assumed.

### Displacement, lines 200–262, and the BP attribution

BP state Proposition 1.3 at lines 300–314, p. 3. Its proof in §6, pp. 23–25, lines 2239–2276 and 2330–2360, gives the leaf deletion law $(M+1)/(M+4)$ for west, the rooted partial component, equation (39) for its displacement, the coordinate projection and the counting argument. A leaf returns immediately and cannot have a distinct harmonic position. The leaf hypothesis fails here. In particular BP's ordinary grid balance need not survive if one drops the currents. The manuscripts need a version allowing parallel extra arcs. Main Lemma 2 supplies it.

Write $P$ for sites with one to three ordinary departures and $D$ for all endpoints of extra arcs. Use the eight-neighbor component $U$ of the start in $P\cup D$. Outside this union, $H$ and $Z$ denote the sites with four and zero ordinary departures respectively.

1. The finite arc support and $k(o)=1$ give a finite nonempty component $U$. Every extra arc touching it stays in it because both endpoints belong to $D$ and are grid neighbors. Other components of $P\cup D$ cannot be grid neighbors of $U$.
2. At $Z$ there is no outgoing arc and hence no incoming arc. At $H$ there are four ordinary exits and no extra incidence. Balance forces all four ordinary entrances, using distinctness of each directed ordinary edge. Thus $H$ cannot border $Z$ along a side. Every crossing of the cut of $U$ is paired with its reverse. Removing these pairs leaves the restriction to $U$ balanced, with zero total internal displacement by summing heads minus tails.
3. The remaining contribution from tails in $U$ is one $h-x$ per neighboring $x\in U,h\in H$. Cancel common sides of the counterclockwise squares centered at $H$. This finite oriented boundary remains balanced at each corner. Every outside center is in $P\cup D$. At a corner all such centers are among the four surrounding sites, so they share a component under eight-neighbor adjacency. Keeping only sides labeled by $U$ therefore preserves balance, including at diagonal contacts and around holes. Their tangent vectors sum to zero. A counterclockwise quarter-turn sends each to the required inward unit vector $h-x$. This proves (2) and Lemma 2.

Let $n=|U|$, $s=|P\cap U|$ and let $b,\ell$ count unfavorable grid sites and extra arcs in $U$, respectively. Under coordinate sum, good partial sites give $1,2,1$. Any partial site contributes at least $-2$ since only two distinct ordinary directions are negative. Full and empty sites give zero. Each extra arc costs at most one. Thus
$$
0\ge s-3b-\ell,\qquad n\le s+2\ell,\qquad n\le3(b+\ell).
$$
The second inequality covers every nonpartial site by an endpoint. Each extra arc comes from a separate link whose indexing corner $v$ is itself an endpoint in $U$, regardless of direction. This proves (3).

### Probability and all starting points, lines 264–315

For a fixed $n$-site set the $3n$ events use distinct grid rotors and disjoint private groups of link rotors. With $M=2^{36}, L=34$, their probabilities are bounded by $2^{-33}$ since $5<8$ and $1-L=-33$. Summing over at most $2^{3n}$ selections of at least $\lceil n/3\rceil$ events gives at most $2^{-8n}$. A doubled spanning tree tour from the root determines its visited set, giving at most $8^{2n-2}$ possibilities, including one for $n=1$. Taking the union over deterministic sets avoids conditioning on $U$. The sum is
$$
\frac{1/256}{1-64/256}=\frac1{192}.
$$
An infinite first circuit bounds all departure counts by the corresponding degrees, so transience has positive probability.

Let $u,c$ count departures in a transient walk from $y$ and a closed prefix from any start in the same configuration, respectively. Total arrivals at $z$ in the transient walk equal $u(z)-\mathbf1_{\{z=y\}}$, since the walk eventually leaves each vertex forever. The closed prefix has $c(z)$ arrivals. Only finitely many vertices and their neighbors enter the comparison on $Q=\{c>u\}$. The excess arrivals there are $\sum_Q(c-u)+\mathbf1_{\{y\in Q\}}$. Outside $Q$ the closed prefix uses a subset of the transient departures, and inside it adds at most $c(z)-u(z)$ arrivals into $Q$ from each $z$. This bounds the excess above by $\sum_Q(c-u)$, forcing $c(y)\le u(y)$. A recurrent start would have closed prefixes with arbitrarily many departures from $y$. This proves start independence configuration by configuration.

Consequently the transience event is invariant under grid translations. Finitely many returns are equivalent to transience. Approximating first by no returns after $m$, then by no returns in $(m,t]$, works by continuity of probability in each monotone limit. The radius-$t$ graph ball is finite. A sufficiently distant translate of the resulting cylinder is independent with the same law and the same approximation error. The intersection differs from transience by probability at most twice that error. Hence $P(T)=P(T)^2$, and positivity gives the simultaneous assertion.

**Citation check.** Angel and Holroyd, arXiv:1101.2484v1, pp. 1–2, Theorem 1 (proof p. 4), supply exactly start independence. Lemma 8, p. 5, locates the first repeated directed edge at the start, which by cyclicity requires a full circuit of returns beforehand. Both original graphs are infinite, connected, simple, undirected and of finite degrees. In each case the cyclic orders are fixed, the rotor advances first, and the argument allows any fixed initial configuration. Neither result is applied to the projected multigraph. BP Lemma 2.1, p. 8, lines 697–715, also states the needed no-repeat assertion for each circuit, including an unfinished one. The direct proofs above suffice independently of these citations.

## Supplement

Line numbers here refer to Sections 6-10. The references to the main note at lines 23–25, 164–165, 186–193 and 216–218 require the prefix argument, Lemma 2, the rooted-set count and the start and translation arguments checked above. I verify the changed hypotheses below.

### Graph and deletion test, lines 27–92

The two ladders have separate internal vertices and distinct pairs of fan ends for both values of $M$. Their common bottom vertex within each ladder has two distinct neighbors there. The edge $UV$ is included once. Rung vertices and fan ends have degree three, $q_2,q_{M-1}$ degree four, and the other fan vertices degree three. Grid degree is $4+M+2+2=M+8$. There are $1+M+4d$ vertex orbits under integer translations. The graph is simple and locally finite.

Two deletions block at most two of the four disjoint rays beyond a surviving grid site. Rays from any two survivors reach the same sufficiently large square boundary free of deletions. For $q_j$ the spoke and the two directions to the respective end rails give paths to three distinct grid vertices, disjoint except at the start. At an end one rail is reached immediately. For either rung vertex the descending own rail, ascending own rail and rung followed by the other ascending rail are disjoint off the start. The continuation from $U$ uses only the spoke to $v$, and that from $V$ avoids $U$ all the way to the opposite ladder and corner. Thus each surviving new vertex has a surviving route to the connected grid. This handles mixed deletions and proves three-vertex-connectivity.

### Harmonic placement, lines 95–159

The ladder formulas have the specified endpoints. Substitution gives $3x_i=x_{i-1}+x_{i+1}+y_i$ and its counterpart because $m$ is affine and $r_{i-1}+r_{i+1}=4r_i$. The first differences of $b$ start at one and increase by $2b_i>0$, so $b_i/i<b_{d+1}/(d+1)$ internally. The barycentric coefficients of $x_i$ at $C,U,V$ are
$$
1-t_i,\quad (t_i+r_i)/2,\quad (t_i-r_i)/2.
$$
They are positive, with the last two exchanged for $y_i$. The distinct parallel levels separate successive strips. Within each strip the rail separation interpolates between positive multiples of $U-V$, vanishing only at the common bottom $C$. This rules out unintended contacts.

At the top, $x_d-U=a(C-U)+(t_d-r_d)(V-U)/2$. Including $UV$ gives the stated $c$. Adding the spoke gives $U=(v+aC+cV)/(1+a+c)$. At $V$ the equation before eliminating $U$ is
$$
(R-V)+(v-V)+a(C-V)+c(U-V)=0.
$$
Substitution gives the stated $h=1+c/(1+a+c)$, with end edge weight $ah$ and spoke weight $h$. The calculation is identical at both ends and reversible.

All reduced weights are positive. A positive interior maximum for zero boundary data is impossible since each interior site averages in the zero spoke endpoint. Negating handles the minimum. Thus the finite square system is invertible. With the actual nonnegative boundary data, each coordinate is nonnegative and an interior zero would propagate along the path to its positive boundary value. The flux $w_i(z_{i+1}-z_i)$ increases strictly by $s_i z_i$. For the west coordinate it ends negative and for the north coordinate it starts positive. This proves strict monotonicity, interior placement and the ordered rays, without any numerical separation assumption.

In particular $v,C,V$ are noncollinear at each end. The formula for $U$ puts it strictly inside their triangle, making $CUV$ nondegenerate. The open spoke $vU$ lies outside $CUV$, and $UV$ is one of its sides. The ladder fits in the reserved triangle. Neither auxiliary edge $CU,CV$ is drawn. The opposite end occupies a separate sector, and all new open edges stay in the open cell. Back substitution and the same three-corner vector cancellation as in main lines 139–145 give unweighted harmonicity everywhere. Translations preserve the geometric order.

### Ladder currents and probability, lines 162–219

The main prefix argument applies on the original graph. Summing balance over both vertices of a rung cancels its transverse edge and equates consecutive signed cut totals. No repeated directed edge gives $|j|\le2$. If both first scheduled exits at a level point down, each used upward edge into that level has its reverse present. Its head must depart by closure, and one reverse suffices by directed distinctness. This gives $j\le0$ at the lower cut, regardless of timing. Both exits up give $j\ge0$ at the upper cut. If both patterns occur, even on different levels, the common current is zero.

Each specified pattern has probability $1/9$ on independent degree-three rotors. Levels are independent. The two patterns at one level are mutually exclusive. The absence union has probability
$$
2(8/9)^d-(7/9)^d\le2(8/9)^d.
$$
Since $2\cdot8^6=524288<531441=9^6$, at $d=270$ the bound is below $2^{-44}$.

Contraction leaves just the bottom cut of each ladder between distinct grid vertices. Its signed sum is $j$. Cancelling within that ladder leaves $|j|$ arcs, oriented from $C$ to $v$ for positive $j$. Balance, ordinary directed distinctness and nearest-neighbor extra arcs are exactly the conditions used in main Lemma 2. Parallel arcs are allowed. Each of the $q$ active ladders meeting the component has its indexing $v$ there, costs at most two in displacement and adds at most two endpoints. Thus $s\le3b+2q$ and $n\le s+2q\le3b+4q$.

There are now two edges in each of the northeast and southwest quadrants. The same $M+1$ favorable positions give $P(B_v)=7/(M+8)<2^{-33}$ for $M=2^{36}$. Each ladder event uses only its own private rung rotors. For fixed sites and selected events with $3b+4q\ge n$, independence gives at most $2^{-33b-44q}\le2^{-11n}$. At most $2^{3n}$ selections give $2^{-8n}$. The root, adjacency and lattice are unchanged, so the main count gives $1/192$. The graph and product law meet all the start and translation hypotheses above.

### Smaller examples and range, lines 222–290

With $M=2^{14}$, the link probability at $L=25$ is $2^{-24}$, and $d=150$ gives $2(8/9)^{150}<2^{-24}$. The ordinary schedules give the following direct check.

| First ordinary exit | Coordinate sums for $k=1,2,3$ | $Y_v$ | Path multiplicity | Ladder multiplicity |
|---|---|---|---|---|
| N | $1,2,1$ | 0 | $M+1$ | $M+1$ |
| E | $1,0,-1$ | 2 | 2 | 3 |
| S | $-1,-2,-1$ | 3 | 1 | 1 |
| W | $-1,0,1$ | 2 | 2 | 3 |

The minimum in each row is $1-Y_v$. If $q$ counts active connections of either construction in $S$, cancellation gives $s\le\sum_S Y_v+2q$. Also $n\le s+2q$ and $q\le\sum_S J_v$. Thus $n\le\sum_S(Y_v+4J_v)$, where $J_v$ counts the two possible agreement or absence events that occur at $v$.

The table gives
$$
\mathbb E\,16^{Y_v-1}\le\frac{1+(6\cdot16^2+16^3)/M}{16}=\frac{43}{512}.
$$
Here the probability of north is at most one and the denominators for the other directions are at least $M$. Each agreement or absence indicator $I$ contributes $\mathbb E\,16^{4I}=1+(16^4-1)P(I=1)\le1+2^{-8}$. All these factors are independent on a fixed set. Applying Markov's inequality at one to $16^{\sum_S(Y_v-1+4J_v)}$ gives a bound with base $2840107/33554432<1/11$.

Take a breadth-first tree in the **induced** eight-neighbor graph, with fixed tie breaking. A grandparent shortcut contradicts depth. After E only E, NE, SE remain possible. After NE only N, E, NW, NE, SE remain. Symmetry covers every direction. A direction-labeled rooted tree recovers the visited set by summing steps from the fixed root. Permitting all further collisions and ignoring other shortcuts only increases the tree sum. For a height cutoff the leaf weight is $1/11$. Each allowed slot independently contributes one plus the corresponding subtree sum in this upper bound. At $a=1/5,b=1/3$ the two recursions give $32/165<a$ and $256/825<b$. Increasing the cutoff includes every finite tree. The root gives
$$
(1+a)^4(1+b)^4/11=4096/6875<1.
$$
This proves positive escape probability for both smaller examples. The same deterministic start comparison and translation argument finish the proof.

Finally let $\tau$ be the end of the last completed circuit, or zero. It is finite almost surely by transience. From its actual rotor state the no-repeat argument applies afresh to the infinite remainder. Its first $t-\tau$ steps have at most $\Delta$ tails counted at each vertex, giving $|R_t|\ge(t-\tau)/\Delta$. This implies the stated liminf. The trivial upper bound is $t+1$. The argument makes no claim that $|R_t|/t$ converges.

## Other findings

- **Minor — main abstract, lines 22–24.** Replace “a closed part” by “a closed prefix from a grid start”. The distinction matters if agreement refers to the initial rotors. For the stated $L=34$ start at $p_0$ and prescribe
  $$
  p_0,p_1,p_2,p_1,p_0,v,p_{L+1},p_L,\ldots,p_2 .
  $$
  This is possible within the first circuit. At $p_0$ the edge to $p_1$ is followed clockwise by the east edge to $v$, and $p_1$ alternates. All other departures shown can be prescribed as first exits. The closed segment between the two visits to $p_2$ has unit current toward $p_0$ throughout the link, yet $p_1$'s first exit was toward $p_2$ and $p_2$'s toward $p_1$. The proof explicitly retains the entire prefix, avoiding this issue.
- **Minor — event definitions, main lines 184–187 and supplement lines 170–179.** Say “first scheduled departures, including at unvisited vertices” explicitly. This is the local schedule convention of main lines 155–157 and supplement lines 232–235. Under it the probabilities and independence statements are correct. Actual visitation is unnecessary.
- **Minor — packaging.** The README links to two whole-proof checks and mentions a work directory absent from this copy. Neither manuscript relies on them.

## Coverage

I checked all mathematical statements and proofs line by line in both TeX files, including the supplement's final section. I compared the text of all eight PDF pages and inspected both rendered schematics. I used the formulas for the embeddings. I also cross-checked the numerical bounds by rational arithmetic, enumerated the smaller local schedules and grandparent exclusions, and checked the two sign constraints over balanced local rung traversal counts. These finite checks are supplementary.

I read the brief, the cited BP definitions, problem and displacement proof, the scope discussion in §1 of the progress note and the Angel–Holroyd model and cited results at the locators above. I skimmed presentation code and surrounding source material. I did not audit unrelated results in those papers, their downstream references or any simulations.
