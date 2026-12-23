# exploding-rate-criterion: referee report

This report was written by an AI model. No person has checked the proof.

The source of [exploding-rate-criterion.tex](exploding-rate-criterion.tex) that was checked has SHA-256 `b238c0b480b20eaaaebbccf0bb54c1c2fcde5964f81ef21f615c91cd9919053b` (its file name was criterion.tex); the report records this checksum. The file here has SHA-256 `8a73f4cb4d79096d81df43acd5f4e719576da441763e4c4ff3df4cdb0100d789`. It differs from the checked source only by three comment lines at the top, the label on every page, the notice on page 1, the section "Provenance of this text" and the document data.

A later version of the source exists, with SHA-256 `1d02bdbce23925341a2357dc2fff875daacd87ab22b95a0b16e6ef8e5170fec7`. It adds an explanation of the chips sent by the initial firings. It is not posted.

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

## Local height condition — VERIFIED

Theorem 1 of criterion.tex uses strong crossing, field independence and nonnegative heights. The gradient and two-step comparisons yield a uniform random time difference. This is a sufficient replacement for the height bound. The derived two-wave comparison and the explicit planar example also hold.

## Three-step criterion — VERIFIED

Theorem 2 works under subgroup stationarity and ergodicity and (1), without the two filling tests or independence. The bootstrap activation profile pays the integer barrier charges. For h>2 the additional hypothesis is ρ≤1/h almost surely.

## Rate criterion — VERIFIED

Theorem 3 under (i)–(iii) or (1) gives a sharp asymptotic test for an individual law. The geometry, passage limit, source rate, integer test and zero-rate bound are detailed below, including a direct proof of the required ergodic limit. Remark 9 specifies the only candidate body. This is a criterion involving asymptotic costs, without a finite decision guarantee. Corollary 11 dispenses with filling and independence if explosion and positive rate hold almost surely.

## Two prescribed rates and finite changes — VERIFIED

Theorem 10 gives the two-experiment equivalence including the wave convention at rate zero. The recovered extrema are homogeneous, and a common convex endpoint function is required. Proposition 12 gives the stated deterministic transfer under its delayed count comparisons.

## Prescribable patterns and i.i.d. — VERIFIED

Theorem 13 includes the conditional finite-pattern hypothesis in addition to (i)–(iii). In particular for i.i.d. heights meeting the filling tests any deterministic limit in probability along a fixed directional subsequence must agree with the last wave there. This gives equivalence of the two shape questions in this class.

## Literal pairwise hypothesis — VERIFIED

The caveat in criterion.tex 228–233 is substantive. I checked the construction in pairwise.tex, including ergodicity of the phase extension and the simultaneous crossing deadline. It fails even with the original height bound under the printed pairwise reading. I also checked the numerical rate obstruction in criterion.tex 1022–1036 against counterexample.tex by independent integer computations.

## Step table

Locations refer to the lines of the checked sources.

| Location | Step | Method |
|---|---|---|
| criterion.tex 52–82,211–233,333–346 | Standing assumptions | re-derived in full in writing |
| criterion.tex 348–379 | Lemma 4 under (1) | re-derived in full in writing |
| criterion.tex 381–394 | Local failure probabilities | re-derived in full in writing |
| criterion.tex 396–411 | Good-box event | re-derived in full in writing |
| criterion.tex 413–435 | Expansion on success | re-derived in full in writing |
| criterion.tex 437–468 | Uniform control of exceptional radii, equation (7) | re-derived in full in writing |
| criterion.tex 472–487 | Passage estimates | re-derived in full in writing |
| criterion.tex 489–492 | Directional subadditivity, independent proof of the needed ergodic limit | re-derived in full in writing |
| criterion.tex 493–505 | Determinism and uniform convergence | re-derived in full in writing |
| criterion.tex 507–520 | Seed equivalence | re-derived in full in writing |
| criterion.tex 522–541 | Explosion and access from minimal sources | re-derived in full in writing |
| criterion.tex 543–552 | Reverse wave comparison | re-derived in full in writing |
| criterion.tex 556–583 | Comparison and Lemma 5 | re-derived in full in writing |
| criterion.tex 585–595 | Rate ceiling | re-derived in full in writing |
| criterion.tex 597–625 | Proposition 6, sufficiency | re-derived in full in writing |
| criterion.tex 627–653 | Proposition 6, divergent maxima | re-derived in full in writing |
| criterion.tex 655–673 | Proposition 6, bounded maxima and monotone extension | re-derived in full in writing |
| criterion.tex 675–705 | Theorem 1, bootstrap detour and path filling | re-derived in full in writing |
| criterion.tex 707–731 | Theorem 1, integer gradient | re-derived in full in writing |
| criterion.tex 733–739 | Theorem 1 conclusion | re-derived in full in writing |
| criterion.tex 741–757 | Corollary 7 | re-derived in full in writing |
| criterion.tex 107–151 | Equal marginals and path example | re-derived in full in writing |
| criterion.tex 153–172,195–202 | Tile and cycle computations | checked by my own computation |
| criterion.tex 174–207 | Explicit shape | re-derived in full in writing |
| criterion.tex 250–298 | Optimization in (3)–(4) | re-derived in full in writing |
| criterion.tex 759–786 | Translation and delay | re-derived in full in writing |
| criterion.tex 792–823 | Lemma 8, marked path | re-derived in full in writing |
| criterion.tex 824–838 | Lemma 8, summing times and zero rate | re-derived in full in writing |
| criterion.tex 842–860 | Inclusions and gauge | re-derived in full in writing |
| criterion.tex 862–873 | Essential infima | re-derived in full in writing |
| criterion.tex 875–894 | Theorem 3, outer half | re-derived in full in writing |
| criterion.tex 895–925 | Theorem 3, inner sufficiency | re-derived in full in writing |
| criterion.tex 927–946 | Theorem 3, inner necessity and wave equivalence | re-derived in full in writing |
| criterion.tex 948–960 | Remark 9 | re-derived in full in writing |
| criterion.tex 964–1002 | Level gap and general barrier | re-derived in full in writing |
| criterion.tex 1004–1020 | Theorem 2 | re-derived in full in writing |
| criterion.tex 1040–1092 | Theorem 10, compactness | re-derived in full in writing |
| criterion.tex 1094–1115 | Fixed-rate source transfer | re-derived in full in writing |
| criterion.tex 1117–1135 | Bound (14) | re-derived in full in writing |
| criterion.tex 1137–1148 | Deterministic compact sets | re-derived in full in writing |
| criterion.tex 1150–1176 | All rates, continuity and homogeneity | re-derived in full in writing |
| criterion.tex 1178–1192 | Ordinary process and (13) | re-derived in full in writing |
| criterion.tex 1194–1215 | Corollary 11 | re-derived in full in writing |
| criterion.tex 1219–1255 | Proposition 12, uniform growth in macroscopic intervals | re-derived in full in writing |
| criterion.tex 1257–1272 | Proposition 12, matching finite changes | re-derived in full in writing |
| criterion.tex 1274–1331 | Theorem 13, low-rate wall | re-derived in full in writing |
| criterion.tex 1333–1345 | Theorem 13, upper extreme | re-derived in full in writing |
| criterion.tex 1347–1362 | Theorem 13, subsequences and i.i.d. specialization | re-derived in full in writing |
| criterion.tex 1364–1384 | One-dimensional aside | re-derived in full in writing |
| pairwise.tex 243–262 and criterion.tex 228–233 | No explosion even with heights 2 and 3 | re-derived in full in writing |
| counterexample.tex 215–259,299–306 and criterion.tex 1022–1036 | Time bounds and rate obstruction | re-derived in full in writing |

---

**Part 2: calculations**

# The random passage metric in criterion.tex

## criterion.tex 52–82,211–233,333–346 / Standing assumptions
The frozen-source definition and nonstabilization convention agree with the source locations in separation.md. The two possible assumption packages each force η≥0. A negative site would fail (1) for a path ending next to it and extending away, or fail (ii) by the rectangles used in allowed.md. Hence the floor recursion is monotone from the initial data, and for one-firing seeds the first repeated count off them is excluded by q−1+q<2q. Under (1) retain the original group. For (i) take a common multiple of the quotient exponent and every tile side. Cylinder events factor for large shifts in this subgroup by field independence. Approximation as in separation.md gives mixing along any nonzero subgroup direction, hence ergodicity. The pairwise observation on line 230 is separate from the inference.

## criterion.tex 348–379 / Lemma 4 under (1)
For m≥2ℓ a maximal-coordinate vertex has a length-ℓ subpath ending there on at least one side of its index. A straight extension in that coordinate is disjoint from the path. Apply (1) to each successive ℓ-suffix to get length ≥2ℓ in O(m) steps. Each point of the extension is now an endpoint of an ℓ-subsegment. Their tests activate a copy translated by any one coordinate step within h+1. Iterating shifts of total length ≤3dm from its starting point covers B₂ₘ(x). This gives constant radii and (7) immediately.

## criterion.tex 381–394 / Local failure probabilities
A failing k-vertex path from a fixed point is detectable within radius k+k^d by finite speed, including the bounding rectangle. With N as defined, all such paths from B_(N/2) lie in B_N and k≥(log N)^γ. Almost sure eventual success of (ii) implies probability of success there ≥1/2 for large k. Choose translates in the point's subgroup coset spaced by a multiple of the subgroup period larger than twice the determining radius plus the dependence range. Their number m is at least exp(c k^(1/γ)) since the excluded scale is polynomial. Failure probabilities agree, and joint independence follows by factoring one set against the union of the others successively. Thus 1/2≤(1−p)^m≤exp(−mp). This is uniform even for different starting cosets.

## criterion.tex 396–411 / Good-box event
For L=floor(m^(1/d)) sum the preceding tails over O(m^d) possible starting sites times m lengths, all ≥floor(L/3). Each shifted third contains at least L/(3 max k_i)−2 complete tile lines. Select every sufficiently large constant number to make the tile fields mutually independent. A positive uniform success probability gives exp(−cL) for no successful tile. There are O(m^d) choices of oriented segment and shift. Thus E_m has a stretched exponential tail, is covariant and is measurable in B_(Cm^d) by the step deadlines. This uses only one successful choice of tiling in (iii).

## criterion.tex 413–435 / Expansion on success
Volume ≥m in the filled rectangle ensures an axis of length at least L. For a unit perpendicular shift, in each end third the unshifted complete line lies inside or immediately outside the successful tile on the shifted segment. Thus an active point appears in each shifted third within the tile deadline. The path from the opposite end along the old segment plus the perpendicular step has between floor(L/3) and L+1≤m vertices. Filling its rectangle for both ends covers the shifted copy. By parallel or serial translations over O_d(m) steps of segments (each costing O(L^d) time), first make a slab of full transverse width, then use another long axis of it to translate back in the original direction. All constructed segments can lie in B_(2m), and their tests lie within the required margins. The initial m^d and subsequent O(mL^d) are ≤Cm^(d+2). The tail for 1+last failure follows by summing over all larger m and reducing the exponential constant.

## criterion.tex 437–468 / Uniform control of exceptional radii, equation (7)
The probability of exceeding (log n)^C anywhere in B_An is summable for Cβ>1 large, so an eventual cutoff holds by the union bound on all n beyond a threshold. For fixed m below the cutoff a maximal separated subcollection of bad vertices covers all such vertices by cubes of volume O(m^(bd)). Record the k selected vertices in path order. The first has O_A(n^d) choices. The absolute components of each successive displacement total at most s, so padding with zeros and counting weak compositions gives at most 2^(dk) binom(s+dk,dk) options. Use (dk)!≥(dk/e)^(dk) by integrating log, to bound this by (C_d(s/k)^d)^k. For k>s exp(−c'm^β)+C₂ log n, log of the factor per selection is ≤log C_d+dc'm^β≤cm^β/2, after enlarging m₀ and choosing c' small. Independence pays exp(−ckm^β) per list. The remaining power n^(−cC₂ m₀^β/2) beats n^d and the sums over m,s,k,n for large C₂. Eventually all counts obey the claimed bound at once. Charge only R>M₀ to m=R−1. For a simple path the covering cubes count vertices without repetitions. The resulting coefficient of s is at most CΣ_(m≥floor M₀)(m+1)^(a+bd) exp(−c'm^β), tending to zero. The term from log n times the truncated polynomial sum is polylogarithmic. The rest costs M₀^a per chosen vertex. Integer A and M₀ suffice by enlargement or rounding.

## criterion.tex 472–487 / Passage estimates
Restarting gives subadditivity even for overlapping seeds since the rule is monotone. The radii are covariant. In each activated box use a straight path of its radius in vertices to double that radius, until reaching |x−y|+R_y. The geometric sum costs at most C(R_x+|x−y|+R_y)^a, integrable to all powers. A shortest path between sites in B_An stays in the box and has length ≤2dAn. Each endpoint is counted at most twice in summing neighboring costs. Equation (7) at one fixed M₀ gives (8) including adjacent points. Any path reaching y starts within dR_x of x in Manhattan norm, giving the lower estimate.

## criterion.tex 489–492 / Directional subadditivity, independent proof of the needed ergodic limit
Here is a direct proof in place of the Durrett citation. Let T be translation by z in the subgroup, U composition with T. It preserves probability and is invertible. First, averages of any integrable f converge almost surely and in mean. For a finite horizon m let H be the positive part of the largest partial sum of g=f−λ starting at index 0 up to length m. On {H>0}, H≤g+UH. Thus ∫_{H>0}g≥∫H−∫_{H>0}UH≥0. For f≥0 this gives P(sup averages f>λ)≤‖f‖₁/λ for λ>0 by increasing m. Bounded invariant functions plus bounded coboundaries b−Ub span a dense subspace of L¹. Indeed in L² the orthogonal complement of the coboundaries consists of invariants since U is unitary, and truncation gives the bounded version and L¹ density. Averages converge pointwise there by telescoping. Approximate arbitrary f by this class with L¹ error ≤2^(−2j). The maximal inequality for absolute errors gives eventual uniform error in averages ≤2^(−j) almost surely, proving convergence. L¹ convergence follows by contraction and density. In particular averages of a decreasing sequence of nonnegative functions tending to zero in L¹ have limiting averages decreasing to zero almost surely, by their integrals.

Write X_n=D(0,nz). They are nonnegative, X_1 integrable and X_(n+m)≤X_n+U^n X_m. The lower limit Y of X_n/n is finite and integrable by the averages of X_1. The inequality with first block one gives Y≤UY, hence equality by integration. Work simultaneously at all shifts. Fix ε>0. At each starting point choose the first length j≤K with X_j≤j(Y+ε), and if none exists take length one with cost X_1. The bad event decreases to the empty set almost surely as K increases. Concatenate until fewer than K places remain. Subadditivity bounds total cost by n(Y+ε) plus the first n sums of X_1 times the bad indicator at the corresponding shifts, plus the last K single costs. Each of those last terms is o(n) almost surely since Σ_n P(X_1>δn)<∞ by integrability. The limiting averages of bad costs decrease to zero by the preceding paragraph. Let K grow then ε decrease through rationals. This proves convergence to Y. Convergence in mean follows since X_n/n is bounded by the L¹-convergent averages of X_1, whose integrals on sets of small measure are uniformly small (handle finitely many initial indices separately). No directional ergodicity is assumed.

## criterion.tex 493–505 / Determinism and uniform convergence
Translation by fixed w changes the two endpoints by costs o(n) in both directions using (8). Therefore the limit is invariant under the entire countable ergodic group and is constant. Taking expectations in D(0,n(z+w))≤D(0,nz)+D(nz,nz+nw) and using stationarity gives subadditivity of constants. Subsequences give integer homogeneity. Divide by common multiples taking rational vectors into the subgroup. The bounds |x|≤μ(x)≤C|x| and triangle inequalities give two-sided Lipschitz control, unique continuous extension, and convexity by homogeneity. For a finite rational net round n down to a multiple of each denominator (including the group index), at bounded spatial cost before applying (8). Comparison in both directions then gives normalized uniform error O(mesh)+o(1) on each compact set.

## criterion.tex 507–520 / Seed equivalence
For distant x follow strictly earlier neighbors from first activation to Q₀. There are at least |x|−dR₀ edges. The polylogarithmic maximum in B_|x| eventually allows an R_x-vertex suffix, contained in B_(R_x)(x). Its cost to activate Q_x is ≤CR_x^a by Lemma 4. Only finitely many x require the extra constant, finite by doubling. This proves (9) and uniform convergence since the maximum extra cost is polylogarithmic. A fixed larger finite seed is itself eventually covered, giving the two comparisons by restarting.

## criterion.tex 522–541 / Explosion and access from minimal sources
A pin q^(dR₀) pays one at each Q₀ point along shortest paths by repeated division. An ordinary addition q times this pin forces that many origin firings and transmission of at least the same successive quotients (a site receiving qk must eventually fire at least k times). Subsequent positive-count sets contain bootstrap from Q₀. Thus minima exist. A bounded support wave stabilizes by monotonicity and its pin upper bound. Ordinary bounded support is impossible because each firing decreases the nonnegative finite weighted sum with weight C−|x|₂² on that support and its immediate neighbors by 2d, even with simultaneous firings. Stable initial heights imply earlier-neighbor paths back to the origin, hence arbitrarily long active paths from it in each minimal process. Any such initial m vertices with m≥R₀ activate Q₀ by the lemma, so T and wave times are ≤τ plus a random constant.

## criterion.tex 543–552 / Reverse wave comparison
The penultimate terminal count plus one dominates the initial wave everywhere including its pin. Adding one commutes with the neighbor floor update, so the domination persists. Outside a finite box with a one-layer margin, all contributing counts are ≤1 and the first activations obey only the bootstrap rule. Seeding that whole box gives an earlier process with times ≥τ−O(1) by seed equivalence. Thus the wave differs from τ by a bounded amount, proving the shape portion of Theorem 3.

# Rate and local comparisons

## criterion.tex 556–583 / Comparison and Lemma 5
At the first overtake at an undriven site the counts were equal there, the lower neighbors had no greater counts and the lower initial field was no larger. Legality therefore transfers. A common integer shift cancels in every Laplacian. Only the origin can exceed the current maximum and it is always a maximizer. Starting v at time s from constant upper count v_s(0) gives subadditivity of origin counts. Dividing t into blocks of fixed length k plus a remainder <k gives limsup ≤v_k(0)/k for every k, hence the infimum limit. Chips stay between zero and max(2q−1,max s) by the update. The Laplacian divided by t thus vanishes. At a vertex with limiting rate ρ the sum of neighbor deficits from the origin divided by t tends to zero, hence so does each nonnegative term. Induction on distance covers all vertices at once.

## criterion.tex 585–595 / Rate ceiling
Terminal g for M−1 has finite support by finite speed. If ζ(0)<q−1 it bounds the M process, impossible. Applying the count shift g with the corresponding change in chips gives v≤g+w by first overtake. In w the origin initially has q and needs its entire neighborhood at its own maximal count in order to fire. Immediately after a new record only the origin has that count. Thus w_t(0)≤ceil(t/2), proving (2).

## criterion.tex 597–625 / Proposition 6, sufficiency
Stabilization produces the required g and conversely g bounds every count and has finite sum, hence a finite number of steps with firings. In the periodic test, diagonal extraction with finite site ranges gives all inequalities everywhere since every vertex is eventually interior. Extend by the shift p, which cancels in the chip inequality. Subtract h to start below zero and compare at each increment. Thus v_t(0)≥floor(t/h)p−O(1) proving sufficiency.

## criterion.tex 627–653 / Proposition 6, divergent maxima
With d_t(x)=v_t(0)−v_t(x), each neighboring deficit is bounded by their sum qd_t(x)−Δv_t(x)≤qd_t(x)+q−1+M. This gives C by distance. Choosing an origin maximizer gives b_i≥−C and the per-step cap gives b_i≤i. Each actual update satisfies the upper chip inequality even when idle by nonnegative chips. Subtract kp+A_n, then take maxima, bounding the sum by the sum of maxima. At wraparound choose an attaining k for phase zero at x. For A_n divergent this eventually excludes k=0 by the lower bound −C. The predecessor has block k−1, so adding p to b₀ places it in exactly the same offset as that predecessor. Diagonal extraction preserves both upper inequalities.

## criterion.tex 655–673 / Proposition 6, bounded maxima and monotone extension
If A_n stays bounded, the origin excess over kp is between zero and sup A_n. Thus the limsups are finite integers, with the same bounds from the deficits and step cap. The upper step and chip inequalities follow using subadditivity of finite limsups, including the shifted transition via k+1. For either construction the shifted b tends to −∞ backwards. Replacing b_i by its running maximum makes counts nondecreasing, preserves the shift, and at the index attaining each new value the predecessor and its neighbors are bounded by the preceding running maxima. This gives both upper inequalities. Negative indices are bounded by h−1−p, so f₀≤max(0,h−1−p) and f_h≤h. All bounds hold including p/h=ρ. Density of rationals gives the exclusion test.

## criterion.tex 675–705 / Theorem 1, bootstrap detour and path filling
On raising lows to q−2, compare inductively all unchanged vertices at their new activation times. If an unseeded raised neighbor x of z helped earlier, at least two unchanged neighbors preceded x. Neither was z and at most one lies opposite z. A perpendicular predecessor y activates the high diagonal y+z−x then high z in two steps in the original process. This meets the raised deadline for z. The same argument for every remaining neighbor of x gives them all by time s+1 for raised time s at x, so x itself by s+2 even from height zero. Under the raised field inductively expose a path one vertex at a time. Any newly added slice of its bounding rectangle has a seed and one previously filled neighbor per site, so it fills by connectedness. Supplying all seeds initially can only accelerate this and no step can stall until finished. At most m^d−m new sites suffice. The extra two fit for m≥2. Thus the original field meets (ii), validating the use of geometry.md.

## criterion.tex 707–731 / Theorem 1, integer gradient
Raise all sites in D to maximal height starting from η⁺, so ξ≥ζ since Δg vanishes outside D. With one extra origin chip, induct on time for nearest and perpendicular diagonal differences ≤1. A firing site at k with a nearest neighbor at k−1 needs at least two k+1 neighbors off the origin. At least one is diagonal to the lower vertex, impossible. At the origin all neighbors must equal k by maximality. A diagonal neighbor at k−1 would have two common neighbors, both at k since they cannot be lower and cannot exceed the diagonal neighbor by two. Each other neighbor of that lower vertex is diagonal to at least one common neighbor, so ≥k−1. The resulting Laplacian ≥2 forces simultaneous firing. This excludes all new violations and gives the first-firing rule exactly by bootstrap, since all neighbors of an unfired site have count ≤1.

## criterion.tex 733–739 / Theorem 1 conclusion
Outside D, v≤g+V=V, and bootstrap on η⁺ seeded by D starts earlier than V. The original background with this seed costs at most two more steps by the detour and Q₀ reaches D in a finite extra time. Thus T≥τ−O(1) uniformly, also inside D by finiteness. Together with geometry.md this proves the bounded difference and shape under (i),(iii) and the local height condition. It also completes the remaining sufficient case of allowed.tex.

## criterion.tex 741–757 / Corollary 7
Local raising preserves field independence, ergodicity by pullback and both filling tests by monotonicity. Use both seed boxes in D. The same V comparison needs no detour to bound T below by the raised bootstrap time from D. Seed equivalence and the original upper bound give μ⁺≤liminf≤limsup≤μ with uniform errors.

## criterion.tex 107–151 / Equal marginals and path example
At the corner there are at most d internal neighbors. The prescribed exterior line supplies one only when one of these is missing. Hence height ≥d is necessary with probability ≥1−δ for arbitrary δ. Equal marginals and countability transfer this everywhere, giving q−2 for d=2. For nonmaximal sites separated by distance ≥3 and of height ≥1, a low neighbor of a seed gets q−2 perpendicular high neighbors by two-step high paths, enough with the seed for activation by three. This proves (1) with ℓ=1.

## criterion.tex 153–172,195–202 / Tile and cycle computations / T
Enumeration (not in this repository) on the smallest field gives 8,6,5,4,5,6,8 for both line orientations. All nonzero displacements of norm ≤2 change the residue mod 5. The independent periodic construction is ergodic by the same cylinder argument as above. For the projected complete directed graph on 0,1,2,3 my exhaustive simple-cycle displacements are zero at length two, ±(2,−1), ±(1,2) at three, and zero, ±(3,1), ±(1,−3) at four.

## criterion.tex 174–207 / Explicit shape
The high graph is connected by detouring around each isolated exception, using high neighbors and diagonals. A first high-site activation through an exception requires two earlier high neighbors of that exception, at least one giving a two-step high detour. Induction therefore identifies high arrival times with graph distances from the high origin. Exceptions eventually activate after some high neighbor and hence enlarge the reached set by at most one in distance. Every projected walk splits by successive repeated residues into simple cycles plus at most three residual steps. Its normalized displacement lies within O(1/length) of the convex hull of cycle velocities. The reverse inclusion follows by reaching each cycle in at most three steps, repeating it, then using convexity of the limit in Theorem 1. All listed velocities satisfy 7x−y≤5 with equality on the edge straddling y=0. That edge meets the axis at 5/7 giving time 7/5.

# Finite schedules and both directions of the shape criterion

## criterion.tex 250–298 / Optimization in (3)–(4)
For a positive increment at i the second inequality is exactly legality after subtracting q times the previous count. When idle the chip count is nonnegative by induction. External counts can be prescribed at zero since they enter only through positive neighbor contributions. At budget r∈[0,1] all undriven firings as early as possible with origin floor(ri) dominate by first overtake. No exterior point can start spontaneously and the support stays in B_N. The possible finite costs are a subset of the listed ratios. Both reach conditions are monotone in support. Empty minima can remain infinite. As ε decreases the escape costs decrease and the filling costs increase, so rationals suffice for the stated extrema.

## criterion.tex 759–786 / Translation and delay
At a fixed z the rate limit gives v_(ceil(δN)+i)(z)−ri≥N min(δρ,(1+δ)ρ−r)−o(N), positive for r<(1+δ)ρ and ρ>0. This is uniform over i≤N, since finitely many small time errors are O(1) and the remaining relative errors can be arbitrarily small. Thus the driven counts fit and the actual process dominates the translated schedule everywhere. Conversely an idle prefix of ceil(δN) allows the actual first N steps as a schedule on the original background, with the origin unconstrained. Sup over i of (ρi+o(N))/(ceil(δN)+i) is at most ρ/(1+δ)+o(1). This holds also at zero.

## criterion.tex 792–823 / Lemma 8, marked path
For τ bootstrap times from Q₀ at most q−1−η neighbors have τ≤τ(x)−2, else x would already have activated, also valid for seeded x. Mark a directed edge to each such neighbor. At positive a_i(x) off zero, if every predecessor count were ≤a_i(x)−1 plus its mark, the neighbor sum plus η would be ≤qa_i(x)−1. Hence follow a predecessor with count at least a_i(x) plus the mark. Time decreases, counts remain positive and increase at least by one per mark, so before time zero the path hits the origin, accumulating ≤a_N(0) marks. Delete each loop including its return edge. The remaining edges have their original orientation and preserve the two upper bounds on length and marks.

## criterion.tex 824–838 / Lemma 8, summing times and zero rate
On x→y the drop is at most D(0,y)+D(y,x)−τ(y), hence at most C(R_x^a+R_y^a) plus an exceptional cost only at finitely many y. Sum this on marked edges, charging each vertex at most twice by simplicity. Equation (7) with |I|≤2a_N(0) gives ≤C M₀^a a_N(0)+Cε_(M₀) N+o(N) including the fixed exceptional sum. Unmarked edges cost ≤1 each, and τ(0)=0. Uniform replacement of τ by μ on B_N proves (10). The ordinary process itself meets (3), so on ρ=0 let N grow then M₀ grow for the outer W bound. T≤τ+O(1) gives the inner bound.

## criterion.tex 842–860 / Inclusions and gauge
A convex compact body containing a ball about zero has a subadditive homogeneous gauge bounded above by a norm multiple, hence Lipschitz by comparison in both orders. At scale t, uniform convergence on K and the unit lattice-norm ball gives both inclusions by evaluating at z/t and using finite speed. Conversely taking the ceiling of p_K(z)/(1−ε), enlarged to the starting time if necessary, gives the upper time bound. Using the outer bound at max(T(z),starting time) gives the matching lower one up to a constant. Divide by scale and use Lipschitz rounding then ε↓0. Any proposed convex limit has |x|≤p≤μ, so its unit sublevel is compact, contains W and recovers p by homogeneity.

## criterion.tex 862–873 / Essential infima
Strict r above the filling threshold gives positive probability of limsup f_N<r for each target slack, and strict r above the escape threshold gives positive probability of liminf e_N<r for some slack. These imply the claimed eventual and infinitely-often events. The countable union of their subgroup translates is invariant and thus full probability. The driven point is fixed for all the successful lengths for that event. Countable rational r,δ,ε suffice, and we already have simultaneous rate bounds on all possible driven sites.

## criterion.tex 875–894 / Theorem 3, outer half
When ρ₊≤r_out, infinitely many escapes by the true process are already excluded at rate zero by (10). Otherwise at any fixed rational slack ε delay by δN rounded up, with (1+δ)(1+ε/2)<1+ε. The new lengths still witness escape at half slack and give liminf cost ≤ρ/(1+δ)<ρ₊, contradicting the essential lower bound ≥r_out. Conversely with r_out<ρ₊ take a rational intermediate r and the translated escape event of full probability. Intersect with the positive probability ρ>r event. The first comparison pays any small fixed δ. The translated gauge changes by at most a constant, so the same strict slack inequality yields failure of the outer inclusion at half slack. No strict inequality at the test endpoint is needed.

## criterion.tex 895–925 / Theorem 3, inner sufficiency
If r_in≤ρ₋, at any realized ρ>0 take rational r strictly between r_in and (1+δ)ρ. The translated inner schedules yield all lattice sites of gauge ≤(1−ε)N−O_z(1) by time N+ceil(δN). For any large t take floor((t−1)/(1+δ)) and let both small parameters decrease. If ρ=0 can occur, the test forces r_in=0. For every small r>0, on a positive-probability filling event (10) applies at the origin, uniformly for lattice approximants to interior points of (1−ε)K. Dividing by N gives the deterministic bound μ(x)≤1+C_(M₀)r+ε'_(M₀), independent of which realization worked. Let r decrease first, M₀ grow next, then use the density of the increasing interiors as ε decreases. This gives K=W and the zero-rate inner inclusion follows.

## criterion.tex 927–946 / Theorem 3, inner necessity and wave equivalence
Copy the true process up to N−ceil(εN/3) after an idle prefix of that length of delay. Inner coverage at slack ε/3 covers the target since (1−ε/3)²>1−ε. The delay absorbs transient count errors and yields limsup f_N≤ρ almost surely. Taking essential infima first gives the required inequality. For W any positive budget suffices since the prescribed origin eventually pays for Q₀ and all later bootstrap activations, with fixed starting overhead. Thus r_in(W)=0. Uniform wave convergence means agreement of the two uniform limits is exactly the o(n) difference on cubes. This proves (5) and (6).

## criterion.tex 948–960 / Remark 9
The finite-speed ball qualifies. The open complement of the intersection is a countable union of the constituent open complements by taking basis elements and one witness each. On a common full event every scaled reached subsequential point lies in this intersection. If its outer inclusion failed, compactness of the speed ball would give a limit of gauge ≥1+ε relative to the intersection, impossible since it contains W with interior. The intersection thus qualifies by outer necessity. A genuine shape must contain it by membership and be contained in it by approximating its interior with reached sites. Only the inner test remains.

## criterion.tex 964–1002 / Level gap and general barrier
After the M−1 stabilization, the origin of w begins with q. For any new maximum its level set before the next record lies inside bootstrap from that origin, since each neighbor at that level contributes at most one and others contribute nonpositively to a site about to join. Thus needing h−1 steps for all neighbors forces gaps ≥h. Under (12), σ(0)=0 and U_i(0)=ceil(i/h) for nonnegative i. For k=U_(i+1)(x) one has i≤σ(x)+hk−1 including k=0, so each preceding neighbor is at most k plus its charge in (12). The chip inequality bounds the new count by k. The initial test also works for negative σ. Hence first firings require i≥1+σ. If σ≥μ−o(distance), finite speed gives the required outer test at every positive slack uniformly, so r_out(W)≥1/h. For separate supporting planes apply to countably many directions dense on the unit sphere, then take subsequential reached points in the speed ball.

## criterion.tex 1004–1020 / Theorem 2
From a seed box of radius ≥R₀+ℓ each first activation has an active ℓ-vertex simple path ending there. Trace earlier neighbors to the seed as needed then extend straight inside, disjoint from the exterior portion. Thus adjacent arrival times differ by at most h+1 by (1). A positive charge is exactly one and requires a neighbor at least two steps earlier. The same count as for (10) gives (12). For ρ₊≤1/h use (6). For h=2 the origin count bound g(0)+ceil(i/2) fits U_(i+2g(0))(0). The same induction gives T≥σ+1−2g(0), which with seed equivalence gives the bounded error.

# Endpoint experiments and finite modifications

## criterion.tex 1040–1092 / Theorem 10, compactness
For all r≥r₀>0 the driven origin achieves the fixed pin needed for Q₀ by a common time and the finite transmissions to Q₀ follow. Thus T_r≤τ+C. Earlier-neighbor paths at first activation have enough vertices for R_y except for a fixed finite set regardless of r. The driven site is already positive and all other sites can follow bootstrap. This gives the cost CR_y^a+D(y,x) from y to x plus one constant for the exceptional set using the r₀ bound. Interchanging sites, dividing by n and using (8) gives C times scaled distance plus a uniform vanishing error. Boundedness on compact sets and extraction on a countable dense set imply uniform convergence along a further subsequence by finite nets, with Lipschitz limit between the two claimed bounds. This also makes each cluster set compact by diagonal selection.

## criterion.tex 1094–1115 / Fixed-rate source transfer
For rational 0<r<ρ₊ there is positive probability of rate ≥r. The union of subgroup translates is full, yielding b with the stated property and time-independent deficits at all fixed sites by the proof of Proposition 6. For z≠b place M_b q^(j−1) along a simple path at positions 1 through k. The outgoing contribution of the next vertex cancels q times the current value before the driven endpoint, and at b the first neighbor pays M_b. Other contributions are nonnegative. For z=b take G=0. Let H_i=w_i(b)−ri≥0. For fixed j an unbounded sequence has a record after j, otherwise take N so far out that the last j+1 values are at most limsup H+1/2 and the last is at least limsup H−1/2. Thus w_(N−j+i)(x)≤w_N(b)+1−rj+ri≤k₀+ri. Integrality gives the floor.

## criterion.tex 1117–1135 / Bound (14)
Subtract ‖G‖∞+k₀ from w_(N−j+i)+G. The preceding estimate makes this ≤0 initially and ≤floor(ri) at z. Off z the field plus shifted Laplacian is at least that in the w process. Therefore every requested increment at equality is legal. At i=j use the deficit to b and G≥0 to get (14). The reverse bound is maximality at z by stability. For any second fixed drive location choose a time offset whose r multiple exceeds the fixed deficit there by two. Then both driven counts compare at the two sources for all i, and first overtake elsewhere shows domination everywhere. Interchanging the locations gives a uniform time error.

## criterion.tex 1137–1148 / Deterministic compact sets
Translating the environment translates both sources and targets. The preceding offset pays for the sources and spatial equicontinuity makes the fixed target shift negligible after scaling. Thus the cluster set evaluated on rational points is invariant. In the bounded weighted product metric distance from any fixed vector to this set is the liminf of sequence distances by relative compactness, hence measurable. On a countable dense collection the distances are simultaneously almost surely constant by ergodicity. The 1-Lipschitz distance functions and their zero sets therefore agree, and continuity of limits determines the entire functions.

## criterion.tex 1150–1176 / All rates, continuity and homogeneity
For 0<s≤r delay the start of the comparison by m=ceil((r/s−1)j). Then s(i+m)≥ri for i≤j. This proves T_r≤T_s≤(r/s)T_r+1. Extracting joint subsequences gives distance ≤(r/s−1)max μ on each compact set between any cluster point at one rate and some cluster point at the other. On the common event for interior rational rates compare any two samples via these rationals on growing balls with the error decreasing to zero. Compactness gives equality of cluster sets at each real positive rate up through ρ₊. If ρ₊=0 only the wave is needed. At positive scaled distances apply (10) at the first driven arrival, which grows at least linearly and is O(n). Since its source count is ≤r times its time, the lower bound on limiting f is μ/(1+C_(M₀)r+ε'_(M₀)). This tends to μ by first decreasing r then increasing M₀. Spatial Lipschitz control gives joint continuity of both extrema, with monotonicity from comparison. For c>0 the integer sequence floor(cn) has bounded gaps and same scaled limsup and liminf as the full sequence by the spatial bound and bounded rounding distances on compacts. The scale ratio tends to c, proving homogeneity. At zero all limits vanish.

## criterion.tex 1178–1192 / Ordinary process and (13)
At positive realized ρ the origin count is at least floor(ρi) by subadditivity. For i≤An it is at most floor(ρ(i+ceil(δn))) eventually because the positive margin absorbs uniform o(n) errors. Comparisons at that one site and the O(n) time ceiling on compact sets yield the same cluster set, taking δ↓0. For rate zero the conclusion is Lemma 8. A deterministic shape forces both extrema at realized rate to coincide with it. Essential extrema are in the support, so continuity transfers these equalities for each rational target and then every target. Conversely a_(ρ₊)=b_(ρ₋) squeezes every intermediate cluster point and compactness gives convergence, with convexity required as stated.

## criterion.tex 1194–1215 / Corollary 11
The proof of Lemma 5 assumes only stable nonnegative heights and explosion. The delay bounds require just these rate limits. All positive-rate implications in rate.md use only translation ergodicity and the gauge hypotheses on K. With ρ>0 almost surely no invocation of W or (10) is left. When ρ₋=0 the inner sufficiency argument still selects r separately with positive strict slack at each realized rate, using simultaneous rational events. The necessity bound takes essential infima only after pointwise comparison.

## criterion.tex 1219–1255 / Proposition 12, uniform growth in macroscopic intervals
Local uniform convergence to a finite continuous function implies finite T at all fixed sites and makes b_n=o(n) by uniform continuity on a slightly larger cube. For a firing at j+1 every neighbor with zero count by j has first time ≤T(x)+b_n−1≤j+b_n. Positive neighbors have gained at least one by that time by induction. The firing site has itself gained one by then, using its first firing if necessary. If the gain is exactly one, the original legality inequality still holds since every neighbor also gained one. This proves the shifted inequality by induction, including idle sites by monotonicity and j=0 trivially. At zero start at max(1,i), iterate with b_(2n) as long as the target time i+ceil(δn) allows. For δ≤1 this gives at least floor((ceil(δn)−1)/b_(2n)) gains uniformly, tending to infinity, and larger δ follows.

## criterion.tex 1257–1272 / Proposition 12, matching finite changes
The site deficits on the finite set of changes including zero are bounded by the distance recursion for both processes. Use (15) and the assumed comparisons at horizon 2n with δ/2. For w dominating the other process use the first delay for comparison then the second for excess over all constant deficits. For the reverse order take the growth of w first then apply the comparison. Off this set the initial heights agree, so induction gives comparison everywhere with twice the delay. Original times on a compact scaled set cost at most A times scale. Choose horizon >2A times scale so the first transfer also bounds the other times within horizon for small δ. The reverse transfer then also applies. Divide and let δ decrease. Equal positive rates give the required delayed comparisons by uniform o(n) control and a positive linear margin, while bounded count differences suffice directly.

## criterion.tex 1274–1331 / Theorem 13, low-rate wall
The prescribed B_R pattern has positive probability together with exterior filling from B_R: this latter event is exterior measurable and has probability tending to one as R grows by seed equivalence. Integrating the strictly positive conditional probability on that event suffices. In d≥2 the wall can be bypassed inside the box, all high sites connect to zero and both normal neighbors of each wall site are supplied. Sweep the wall by increasing transverse coordinate sum from a corner, using also a preceding or exterior site in each tangent direction. The threshold ≤d is paid. Thus M=1. Up to time m the one-wave cannot detect endpoints of the wall. For an infinite wall its first activation is impossible since only one side can have a neighbor and the threshold is ≥2. Thus source gaps ≥m+2 by the level comparison, giving essential infimum zero also on M=1.

## criterion.tex 1333–1345 / Theorem 13, upper extreme
One-chip rates exist by the same subadditivity, zero when stabilized. They increase weakly with the replacement radius. The limit is measurable outside every fixed box by discarding initial radii. Field independence therefore gives independence from every cylinder, hence by approximation from itself, making it constant. For each R the maximal replacement is absolutely continuous in law by positive conditional probability of that finite pattern. If λ_R>0 the replacement has M=1, so the constant limit is ≤the essential supremum on M=1. Conversely for each original field, once B_R surrounds the support of g and its neighbors, replacement dominates ζ. One added chip dominates w and the fixed error g disappears after division by time. Hence the limit dominates ρ almost surely and therefore ρ₊.

## criterion.tex 1347–1362 / Theorem 13, subsequences and i.i.d. specialization
At fixed x≠0 apply (10) at T([nx]) and divide by n using the linear upper and lower time bounds. The lower limit is at least μ(x)/(1+C_(M₀)ρ+ε'_(M₀)). First choose M₀ large then bound ρ by a sufficiently small positive constant on a positive-probability event. The upper limit is ≤μ(x) always on the full event. A deterministic subsequential limit in probability gives a further almost sure subsequence by selecting summable error probabilities. It must meet every such lower bound and the upper bound, forcing μ(x), also trivial at zero. On rational x this identifies any continuous deterministic shape. Theorem 3 gives the converse and rate test. For i.i.d. heights the corner test gives η≥d and an exterior line forces positive mass at q−1, so every nonconstant case admits such b by independence. The constant maximal case propagates at unit speed.

## criterion.tex 1364–1384 / One-dimensional aside
The line and path tests are automatic in one dimension. A nonempty set of nonpositive sites exists almost surely in any other ergodic law than constant one. Its endpoint probabilities along each period class are constant and summable so no finite first or last site exists. For each pair straddling zero the given tent has slope sequence 0,1,0,−1,0 with the middle plateau possibly absent and a drop at zero of at least one. Thus the second difference is +1 at each endpoint and nonpositive elsewhere. Distinct endpoints can absorb one chip each. Summing m tents bounds every m-chip odometer by finite support via first overtake, even if some heights are negative. For constant one the counts reach distance n first at n+1 in the ordinary process and n in the wave for n>0.

# From the calculations on the companion notes

## pairwise.tex 243–262 and criterion.tex 228–233 / No explosion even with heights 2 and 3
At strict interior sites and their neighbors the capped distance is a minimum of affine functions, thus coordinatewise concave. Its Laplacian at zero is ≤−1 because one step toward a nearest side decreases the value and the cap rules out increases. At each boundary site the Laplacian is ≤1 from the one possible inward neighbor, and vanishes outside. Sum M functions for disjoint boundaries. The positive terms are absorbed at height two and at zero the decrement pays M. This finitely supported integer supersolution bounds all firings by first overtake. Thus the pairwise wording genuinely matters even for the original height bound.

## counterexample.tex 215–259,299–306 and criterion.tex 1022–1036 / Time bounds and rate obstruction
Apply the comparisons derived in allowed.md at h=6 for the wave and slow event, h=4 for the fast event, with requests at F+4j. The slopes give exact wave times 15n and ordinary times 15n+1 or 13n+1. Bounded residue corrections from P and 23 extra steps prove the full axial limits. F(0)=1 forces rate at least 1/4 on the fast event, while the slow gap gives at most 1/8. P₆ works in (12) for every schedule of cost ≤1/6, hence 7ne₁ requires ≥15n+1. An outer body must contain (7/13)e₁ by the fast event. Choosing n=floor((1−ε)N/13) gives an inner target with 15n+1>N when ε<2/15. Thus r_in≥1/6 and (5) fails.
