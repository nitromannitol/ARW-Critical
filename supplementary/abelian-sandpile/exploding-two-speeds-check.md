# exploding-two-speeds: referee report

This report was written by an AI model. No person has checked the proof.

The source of [exploding-two-speeds.tex](exploding-two-speeds.tex) that was checked has SHA-256 `ac3ee3f21ebfc535de21e9f6f4a334031b8e3850e2a8997b64d9876f810a32b1` (its file name was separation.tex); the report records this checksum. The file here has SHA-256 `6e441ceec5eebe0b86114280a0db5a84850cc01f0249b20e9b323ce70183632a`. It differs from the checked source only by three comment lines at the top, the label on every page, the notice on page 1, the section "Provenance of this text" and the document data.

A later version of the source exists, with SHA-256 `6517c6d7aa6bcc11d15863844d4b014a27b048f409b9ac20c59b3fa85f1777bf`. The statement checked here is unchanged in it; it adds a section with a second theorem, which this report does not cover. It is not posted.

The report covered several texts of one project. Part 1 is its verdict on this text, its remarks on the statements and its table rows for this text; quotations of two statements of the published paper, the statement of the task, the other rows, the file records and the column of links are omitted. Part 2 is the calculations of the same agent; links to files that are not in this repository are plain words. File names in the report that are not links are of files that are not in this repository, apart from the texts posted beside this one. No objection or limit on this text was removed.

---

**Part 1: verdict**

## Statement fidelity

The submission exploding_rand.tex, lines 1195–1199 and 1216–1232, reads

[Quotation of the source omitted.]

[Quotation of the source omitted.]

[The statement of the task is omitted.]

One distinction matters for the positive statements. Line 1130 says

~~~text
	There exists a constant $K < \infty$ so that for all $x,y \in \Z^d$, $\eta(x)$ and $\eta(y)$ are independent if $|x-y| > K$. 
~~~

The field version of finite dependence used for the general positive theorems strengthens this to independence of sigma fields on separated sets. Stationarity and ergodicity may be under a finite-index subgroup. The submission permits a fixed lower bound, including negative heights. Path filling forces nonnegativity. I therefore use stable nonnegative integer heights on the nearest-neighbor lattice in d≥2, with Manhattan distance, and count the transfers from frozen initial topplings in the filling tests as in the source recursion. Suppressing these transfers would make the exterior line test impossible. The counterexample already has mutually independent heights and answers the proposed unconditional extension negatively.

## Separation — VERIFIED

Theorem 1 of separation.tex works for every d≥2. Both filling tests hold for all configurations. One chip suffices. The wave time per unit distance has liminf at least 1+(B−1)/(2L), also true for ordinary times on the slow event. On the fast event ordinary limsup is at most 1+6/L and the origin count is exactly ⌈t/4⌉. Letting B grow at fixed L gives arbitrary separation and increasing L first permits arbitrarily high density of maximal sites.

## Step table

Locations refer to the lines of the checked sources.

| Location | Step | Method |
|---|---|---|
| separation.tex 31–40,122–129 | Source conventions | cited result with hypotheses checked |
| separation.tex 42–76,90–120 | Law in Theorem 1 | re-derived in full in writing |
| separation.tex 130–146 | Planar row seed | re-derived in full in writing |
| separation.tex 148–171 | Planar column seeds | re-derived in full in writing |
| separation.tex 173–197 | All line positions | re-derived in full in writing |
| separation.tex 199–212 | Path and explosion | re-derived in full in writing |
| separation.tex 216–235 | Delay comparison | re-derived in full in writing |
| separation.tex 237–268 | Slow field | re-derived in full in writing |
| separation.tex 270–285 | Source gaps | re-derived in full in writing |
| separation.tex 287–299 | Fast comparison | re-derived in full in writing |
| separation.tex 301–345 | Fast table | checked by my own computation |
| separation.tex 324–358 | Fast event and contradiction | re-derived in full in writing |

---

**Part 2: calculations**

# Separation under independent heights

## separation.tex 31–40,122–129 / Source conventions / C
In exploding_rand.tex 175–185,310,329–330,362–375,660–691 the state after prescribed firings includes their Laplacian, distance is Manhattan, the closure adds only exterior nearest neighbors, and an n-wave freezes the origin at n with the bare floor recursion elsewhere. This gives line seeds internal or one lattice step outside, simultaneous deadline Σk_i, and a one-wave equal to bootstrap. Indeed before any repeated firing a nonseed receives at most q chips total and initial height is ≤q−1, too few for two departures. The later notation s′₀=η in the path and line hypotheses needs η as the underlying background for this reading. With literally no initial chip transfers every tested nonseed starts stable and no such exterior line could fill anything.
## separation.tex 42–76,90–120 / Law in Theorem 1
Reflecting the first coordinate sends [1,L] to [−L,−1], a whole period of the base table. Translation by the stated periods preserves strip parity, row residue, the sum residue in extra coordinates and the independent fair choices. An invariant event approximated by a cylinder to probability error ε has joint probability with its far translate within 2ε of the product for that cylinder. Let ε decrease to zero to get probability equal to its square (cylinder approximation extends to the generated σ-field by complements and truncation of countable unions). All extra heights are deterministic raises disjoint from the choices. The origin is high, its first reflected neighbor is a fair choice. There are at most three nonhigh sites per horizontal period and only column 1 at row residue zero can be below q−2 in two dimensions.
## separation.tex 130–146 / Planar row seed
Ignore all raised heights and extra directions. At nonzero residue the outer two of the triple have the two adjacent high seeds. At zero residue the preceding row exists and can fill 0,1,2 successively, then the original M has its right and upper neighbors and A has three. Once a row fills, at distance a all regular columns propagate by a, G by a+1 from column 4 and predecessor, M by a+2, A by a+3 via 0,M and predecessor. Total ≤2B+7.
## separation.tex 148–171 / Planar column seeds
From any of 0,A,M the two rows B−1,2B−1 have all three high seeds by time two. Within B steps column 0 and both M runs of nonzero residues fill. M at B uses both vertical neighbors by B+1. G at B follows and can spread to 1 and 2B−1 by 2B+1 using M. The last G is high, then M at 2B follows and A finishes by 2B+4 using the preceding high A at zero residues. Remaining columns cost at most L−4 after G. From G, reach column 4 everywhere by B, or from a farther column by L−5. From that time G at distance a above B or 2B activates by a+1, M there by a+2 for a>0 and by four for a=0. A and 0 at the two high A levels activate by five. The farthest 0 from those is at distance ≤B−2 (the two runs overlap), hence all by B+3, and A by B+4. The other high columns fill directly. Each bound leaves at least one step for exterior projection.
## separation.tex 173–197 / All line positions
For a planar line the high projected seeds are available within one step and all their extra-coordinate copies within another (d−2)(K−1) steps. For d≥3 the spare d−2 steps cover projection. For a line in an extra direction choose the varying coordinate in the middle half realizing the required sum residue (half the side exceeds Q). The planar tile there is high, so from a line point or its adjacent projection distance at most L+2B−2 suffices. Its high column 0 transmits to all layers with cost ≤(d−2)K−K/4, paying the repeated planar time since K/4≥L+2B. This checks the simultaneous test on the prescribed tiling, also at interfaces.
## separation.tex 199–212 / Path and explosion
A seed reaches a full high column by moving out from A or G or following high M to the preceding high-A level (move upward in residue from a nonzero one). Fill a tile then neighboring tiles via exterior lines. This costs C(distance+1) for fixed dimensions and periods, so from one vertex of a long path of m sites the whole bounding box fills within C(dm+1)≤m^d. One chip at the high origin therefore makes the ordinary process cover the lattice, since after its first firing each bootstrap activation is dominated by an ordinary first firing by induction. Finite-time stabilization is impossible by finite speed and the least wave parameter is one.
## separation.tex 216–235 / Delay comparison
Before time P(u), bootstrap needs q−η(u) active neighbors with P(w)≤P(u)−2 by first failure. Each would contribute at least one to the forbidden sum. For the repeated count, if next upper count is a then t≤P(u)+ha−1, including the zero plateau. Substituting in the neighboring upper bounds gives at most a+max(0,ceil((P(u)−1−P(w))/h)). At count a the site stays stable, and a smaller count gains at most one. The origin gap gives its bound directly and the initial upper counts are nonnegative even with negative delays.
## separation.tex 237–268 / Slow field
Let m_j=min(d_k,h−j). Vertical changes are by ≤1 except that m₀−m_(B−1)=d_k. Horizontal forward increments are 1+m_j into A, 1 into M, 1+d_k−m_j into G, and 1 elsewhere including interfaces. Thus only A and G can have a horizontal cost, one each, G only at nonzero residue. Only A and M at zero can incur the vertical cost one. These are within all base heights. All raises have zero delay. D changes by at most one along extra edges. The strip base is independent of D for even k and adds D for odd k, where D+min(h−D,h−j)=min(h,D+h−j). Hence no extra edge costs. Two strips increase delay by h, giving the stated asymptotic.
## separation.tex 270–285 / Source gaps
Set delay h just on strip zero. Within distance B−1 affected sites are unraised there on the slow event, because other random choices and maximal layers of that strip have larger distance. Other strips tolerate raises. A first early activation by time B−1 cannot leave this ball by finite speed. Thus the first neighbor requires ≥B bootstrap steps. Stable sites cannot raise the current maximum, and the origin begins with q so raising its own maximum needs all neighbors at that level. Upon a new maximum it is alone there. Reaching that count from one below needs q−η positive neighbor contributions from sites already there, so the level propagates at most as fast as bootstrap. The next source firing is at least B+1 steps later, yielding the stated bound and permitting the delay comparison with h=B−1.
## separation.tex 287–299 / Fast comparison
Before time 1+F(u)+4a each neighbor has at least max(0,a+ceil((F(u)−F(w))/4)) scheduled firings by counting the arithmetic progression. At u the previous a firings have already been required. Thus if the actual count is still a the test gives a legal next parallel firing, and otherwise the bound already holds.
## separation.tex 301–345 / Fast table / T
My exact-integer check (not in this repository) evaluates all four planar neighbors from the displayed offsets and verifies every componentwise ceiling bound. Rows −5 through 3 exhaust the transition rows and all tails because the absolute-value changes and offset triples repeat outside. Strips −2 through 2 cover the two interfaces and each bulk type. For i≤3 the outside horizontal relative values are −1 or 1 on the left and 10 or −6 on the right, independent of L. At i≥4 the non-interface differences are fixed unit slopes, with special cases i=4,L−1 where L cancels. Thus L=8 includes all local differences, with 9 and 13 as checks. The program also exhausts planar seed lines for three test tiles, with maximum internal times 38,41,59 respectively.
## separation.tex 324–358 / Fast event and contradiction
For negative strips the smallest possible horizontal term is at least 1 by the last offset −(L−1)−2 plus L+2. Nonnegative strips give a zero only at the horizontal origin with the other coordinates zero after adding absolute distances. The table meets even the periodic zero-residue requirements on tail rows. The two deficits at y=0,k=0 are covered by the added chip and the fast choice, or by one positive extra-coordinate contribution off the plane. Thus v_t(0)≥ceil(t/4). At level one the neighbor needing two chips cannot join before elapsed time three by bipartite distance, giving gaps ≥4 by the maximum argument. The fast slope upper bound 1+6/L follows from the offsets. Subtraction from 1+(B−1)/(2L) leaves (B−13)/(2L)>0, excluding a common deterministic limit on the two events and wave approximation on the fast one.
