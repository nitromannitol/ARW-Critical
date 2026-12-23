# exploding-heights: referee report

This report was written by an AI model. No person has checked the proof.

**What this report covers:** the theorem of this text, and the lines of `support.tex` that its proof uses, which the step table below includes. **The text rests on two texts without a separate referee report.** Its proof uses constructions of `support.tex` and `binary.tex`, posted beside it as [exploding-support.tex](exploding-support.tex) and [exploding-binary.tex](exploding-binary.tex); each has only the writing agent's own check ([support](exploding-support-check.md), [binary](exploding-binary-check.md)).

The source of [exploding-heights.tex](exploding-heights.tex) that was checked has SHA-256 `4f09bd947f72349f5d034870641131296274b48abc10ddf5c0ff352bdc6a5c2c` (its file name was allowed.tex); the report records this checksum. The file here has SHA-256 `b0a33811908e8814fe2e587b4db6190a22c7361eef5ed0e980dc769ca4edb274`. It differs from the checked source only by three comment lines at the top, the label on every page, the notice on page 1, the section "Provenance of this text" and the document data.

A later version of the source exists, with SHA-256 `0767c92fef9ad0f595ea2e431ab98f6614e4eb2ac4f1c9eca08f1040e95118bf`. It changes the page margins, the wording of the standing assumptions and one reference; the content of the theorem is unchanged. It is not posted.

The report covered several texts of one project. Part 1 is its verdict on this text, its remarks on the statements and its table rows for this text; quotations of two statements of the published paper, the statement of the task, the other rows, the file records and the column of links are omitted. Part 2 is the calculations of the same agent; links to files that are not in this repository are plain words. File names in the report that are not links are of files that are not in this repository, apart from the texts posted beside this one (support.tex is exploding-support.tex there, binary.tex is exploding-binary.tex). No objection or limit on this text was removed.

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

## Allowed sets — VERIFIED

Theorem 1 of allowed.tex gives the universal guarantee precisely for subsets of the top two heights or sets missing [d−1,2d−2], among feasible sets containing 2d−1. The latter case forces a high grid and both limits are the lattice norm. The former follows from criterion Theorem 1. All other supports allow independent-site failures of arbitrary severity. I checked the shifted schedule in support.tex including the extra case with no z coordinates, and the two-branch schedule with zero height.

## Step table

Locations refer to the lines of the checked sources.

| Location | Step | Method |
|---|---|---|
| allowed.tex 36–56,94–111 | Theorem 1, possible supports | re-derived in full in writing |
| allowed.tex 113–127 | Axis constraint | re-derived in full in writing |
| allowed.tex 129–143 | Lattice norm limit | re-derived in full in writing |
| allowed.tex 145–219 | Exhaustion and law | re-derived in full in writing |
| allowed.tex 229–250 | Interior completion | re-derived in full in writing |
| allowed.tex 252–265 | Uniform completion by slices | re-derived in full in writing |
| allowed.tex 267–301 | Seed lines and single seeds | re-derived in full in writing |
| allowed.tex 305–320,389–398 | Both comparisons | re-derived in full in writing |
| allowed.tex 322–365 | Lower profile over pairs | re-derived in full in writing |
| allowed.tex 367–385 | Gaps on the slow event | re-derived in full in writing |
| support.tex 139–157,211–255 and allowed.tex 400–418 | Three-column shift and size | re-derived in full in writing |
| allowed.tex 422–464 | Two-column interpolation | re-derived in full in writing |
| allowed.tex 466–495 | First branch table | checked by my own computation |
| allowed.tex 497–503 | High region | re-derived in full in writing |
| allowed.tex 505–524 | Second branch | checked by my own computation |
| allowed.tex 526–544 | Additional values in E | re-derived in full in writing |
| allowed.tex 546–562 | Source adjustment and Theorem 1 conclusion | re-derived in full in writing |
| allowed.tex 565–618 | Height-zero illustration | re-derived in full in writing |

---

**Part 2: calculations**

# Which supports force convergence?

## allowed.tex 36–56,94–111 / Theorem 1, possible supports
The hypotheses match the field reading of exploding_rand.tex 1104–1186. A path with a prescribed site in its box but off the path can be made by taking an L with its arms on adjacent faces of an arbitrarily large cube containing the site in the interior. Negative heights cannot activate even with all neighbors, excluding them simultaneously. Each off-box line supplies at most one chip per interior site, so a high site must be possible. Conversely the centered defect every fifth coordinate is interior. Project the seed line to high sites by one step, choosing an adjacent line parameter to avoid the center if needed. From that point to a prescribed noncentral site the Manhattan distance is at most 1+4(d−1). A path through the center can reorder the two steps if they turn, or detour two extra steps along a perpendicular axis if straight. Hence even with one final step to activate the center the time is at most 4d+1≤5d. One seed, including a defective one, reaches the high connected part, hence a complete line, in bounded time. Across a face use the entire incident line parallel to that face. Travel to distance n therefore costs O(n+1), giving the path deadline m^d for sufficiently large m. Independent uniform center choices and deterministic high sites have exactly E, with ergodicity by the cylinder argument in separation.md.

## allowed.tex 113–127 / Axis constraint
Take the tile containing an axial site, with each transverse coordinate zero at that tile's upper endpoint. There are at most two axial and d−1 transverse internal neighbors. An exterior seed line parallel to the axis beyond the opposite transverse endpoint can add one neighbor only if that side is a singleton, which also removes one internal neighbor. Thus even with every other site active, q−η≤d+1 is necessary. Each such bad-height probability is at most δ for every δ and therefore zero. The finite quotient by the period subgroup has some exponent b₀, so countable translation supplies all lines of the b₀-grid.

## allowed.tex 129–143 / Lattice norm limit
In the second alternative every such grid site is high. A shortest grid walk reaches all vertices with at most one nonmultiple coordinate by moving multiples first. The wave is the one-wave and one ordinary chip suffices. For each target choose its elementary grid cube and a monotone edge path between opposite corners, extended in its last direction to the path threshold for 2n. It remains simple, contains the target in its bounding box, and has all distances from zero at most the target distance plus O(db₀+1+log(2n)^γ). Bootstrap then fills in O((1+log(2n)^γ)^d) more steps simultaneously for all targets. Ordinary times are at most this plus one and both obey the lower bound by finite speed, yielding uniformity, also on dilated cubes. For the other sufficient alternative the low-site condition of criterion Theorem 1 is empty. Its proof is checked separately.

## allowed.tex 145–219 / Exhaustion and law
Failure needs both a height below q−2 and a height in [d−1,q−2]. If these roles cannot coincide, q−2 is present and some b≤d−2. Otherwise q−b−2 lies between 1 and d−1. Choose L first, B second, then J, W, K in that order. In each pattern every prescribed value belongs to E and the independent additional choices realize all of E. At additional sites s is d−1 mod 4B since K/(2d) is a multiple of 4B. They miss both designated crossing residues (the wider D=h set need not be avoided). Their distance to tile faces exceeds 100p−1. All random variables are individual independent site choices with periodic laws, giving field independence and subgroup ergodicity. Reflection makes the horizontal intervals whole strips.

## allowed.tex 229–250 / Interior completion
From complete columns, 8 costs two steps because each defect is isolated and interior. In the two-column pattern activate M at residues 0,1 from 3, continue along the first transverse coordinate from a high starting point in the tile at distance ≤B using also column 3. A then has both side neighbors. Its remaining lows are interior, pairwise nonadjacent since j changes along every transverse edge, so even height zero works. In the three-column case, after high A and G, every nonzero residue on M traces to 1 or B−1 by a direction with B steps available, staying off 0. At j=0 at least one w-coordinate is interior (corner sums give j in [1,r+1]). Thus ≥r+1 w-neighbors and high G give the threshold r+2.

## allowed.tex 252–265 / Uniform completion by slices
Now on A and G for fixed z both side neighbors are present. Each column has a full active residue, threshold at most r in w. In dimension one the residue gaps and end gaps are bounded by B. In higher dimension, from any point with B margin, trace the full tree of r negative-coordinate choices for the distance modulo B to the active residue. The leaves are active and all nodes lie in the tile. This fills the inset by B. Attach at most 2rB slices one at a time, each with support from its predecessor and an active residue of the lower-dimensional sum. The recursion costs at most B+2rB times the lower-dimensional bound (with an enlarged constant), with sides large enough after the bounded insets. Hence C₀ is independent of W,K.

## allowed.tex 267–301 / Seed lines and single seeds
Horizontal projection and transverse propagation cost 1+(d−1)(K−1) before completion. For another orientation keep the fixed coordinates of the projected line, changing its free coordinate to realize s=2B or 0 mod 4B in each strip within 4B of the target level. Every such segment is high. Between consecutive strips adjust at the high edge, cost ≤8B per change. Including the final adjustment and movement in other transverse coordinates the time is at most 1+W+8B(W/L+1)+(d−2)(K−1). W>C₀+2 then large K gives both deadlines. A single seed can step to a complete column directly except on three-column M, where row 0 steps to B−1 and all other residues can advance to B−1 through highs. From there use high A then 0. A transverse line follows, giving linear propagation as for the centered example and M=1 at the high origin.

## allowed.tex 305–320,389–398 / Both comparisons
For bootstrap an early arrival at time t<P requires neighbors with delay at most t−1≤P−2 by first failure, each costing ≥1. For the ordinary count envelope l at time t+1, t≤P+hl−1 even when l=0. Substitution gives neighboring count at time t at most l plus the positive-part ceiling in (1), so at count l firing is impossible and below l there is room for one. The origin bound follows from the gaps. Conversely, before a request 1+F+al the number of requests at a neighbor equals the positive part of l+ceil((F−F')/a). At count l this ensures legality by (2), and a larger count suffices automatically. This proves the comparison used from binary.tex directly.

## allowed.tex 322–365 / Lower profile over pairs
π₀ runs h,h,h−1,…,0. Only its jump from residue 0 to B−1 can cause a transverse drop ≥2. Truncating by h−m and then by D preserves the unit bound elsewhere. Each jump costs at most one per decreasing direction since offsets range in [0,h]. In the first strip horizontal excess over slope one is min(D,π) entering A and D−min(D,π) leaving the variable group. In the second it is max(D,π)−D and h−max(D,π). No excess at joins. Thus a single charge at A is excluded at its high sites, and the exit charge vanishes at 0,1. In three columns variable sites at 0 can pay r+1, and all remaining charged sites can pay one. In two columns the boundary has π=h and neighbors ≥h−1. Interior A at 0 can pay q−1−b≥d+1. At deterministic openings both horizontal increments are ordinary, and the variable offsets on neighboring transverse lines are within one of the opening value by D. Free strips have constant offset, the additional sites have no charge. There are J gains h per 4JL horizontal units.

## allowed.tex 367–385 / Gaps on the slow event
The ball of radius h avoids s=2B mod 4B. Keeping all optional raises off in strip zero within it costs finitely many coins. Concentrating the gain h in this strip keeps all the preceding inequalities locally (use D=h in the first strip formula), independent of extra heights in 8. A violation through step h would be in this ball. At (1,0) the temporary bound is 1+h. At any first new ordinary maximum the origin is alone because every other site started stable. From one level below, joining that level requires at least the bootstrap threshold of neighbors there. The origin began with q chips after addition and needs all q neighbors at its new level before raising it. Hence gaps ≥h+2. The original profile now applies indefinitely, including on the wave for all events.

# Fast schedules and the support dependency

## support.tex 139–157,211–255 and allowed.tex 400–418 / Three-column shift and size
Use the x of allowed.tex directly as x in support line 230, since the argument passed is x+1. The height on the left of the comparison becomes H(x,w,z). At k≥0 the offset after adding 20 is nonnegative on 0,…,3, with zero there possible only for nonzero Y. At k<0 even the final regular column gives L+25−6−(L−1)−20=0 in strip −1, and that column has its own flat prescription. All preceding columns there are positive. At x=−1 the only zero after adding the norm is v=0. Subtracting (1+25/L)|x+1| and 2|Y| cancels the strip term. For the short table the remainder is bounded by 20+20+4+4(1+25/L)<60. Beyond it use 24+i−(i+1)(1+25/L) or −26−i+(i+1)(1+25/L), both within 60. The additional truncation error in Φ is ≤2R₀. Thus distance from (−1,0) times three plus p bounds G, and the axial slope is 1+25/L.

## support.tex 256–283 / Three-column ceiling table / T
My program (not in this repository) computes signed horizontal ceilings by integer division and exhausts the projected decreases for i=0,…,4 in the five listed cases. The tests give every stated lower bound, vertical changes even of magnitude ≤10 and at least one decrease at each low site. The finite list suffices because outside [−3,1] and its immediate neighbors everything depends only on sign and on the position relative to j=0. Taking B=1009 represents all these cases for every B>1000. Absolute strip bases cancel except at i=0 where the left relative offsets are 6 or −22 and the special column contributes −20 when Y=0. Thus L and strip magnitude disappear. A strict projected decrease remains strictly positive after adding the norm change ±1, so v contributes rv, enough for every threshold r+2, even without z.

## support.tex 281–299 / Three-column exterior and source
Regular columns i≥5 have a downhill horizontal neighbor and unit steps in the bulk. At a join the rightward step from i=L−1 in nonnegative strips is 22+b₀ in [2,10], and from a negative regular end it is b₀−6 in [−10,−2]. The exceptional endpoint decreases the incoming value by up to two. At x=−1 itself adjacent offsets differ from the special one by at most 10. Decrease a w component aligned with the sign of Y, or any nonzero one if Y=0 since the special part stays flat. If w vanishes reduce z unless at the source. Thus no negative charge and a strictly earlier neighbor away from c. At c use the source chip if testing support.tex itself. The request induction is the comparison above.

## allowed.tex 422–464 / Two-column interpolation
For g the distance from i=2 to the endpoint is L−3 with absolute change L+83 or L+104. For f the corresponding pairs are (L−3,L+101) or (L−4,L+74). Thus successive rounded moves have magnitude one or two. Values are nonnegative since negative entries are paid by at least L+128 and endpoints are nonnegative. At each specified point the difference g−3|t|−f lies in [−50,50] by substitution (use the first g step at negative i=3). Over each common interpolation interval the real difference retains these bounds by affinity and the floors retain integer bounds. The special endpoint changes by ≤3 from equality. Therefore the second minus first branch is at least 150 at l=0 and at most 250−l elsewhere. At l≤250 each coordinate of v is between 3B±250 so m≥h and j=0 requires t=−1. The f offsets differ from (1+128/L)|x+1| by ≤54+4·1.5 at the knots and by at most one extra after rounding. This proves (3) including the axial slope, since |v_*|=3B(d−1)<p and v=0 on the axis has fixed l.

## allowed.tex 466–495 / First branch table / T
Integer test (not in this repository) reproduces all fifteen pairs for each strip sign including k=0, computing both ceilings and projected differences. Outside [−3,1] the adjacent t offsets have constant slopes. L cancels at i=0 and i=1. At i=2 changing the first interpolation step between one and two preserves its sign and ceiling. A vertical change is zero or a multiple of three of magnitude ≤15 so no negative term after adding ±2. The score H+rv pays one on 0, two on A except at t=−2 where A is high and at −1 where the score is 2+2r=q. On M it pays two except possibly where j is 0 or 1 and M is high.

## allowed.tex 497–503 / High region
Between the table and next strip the interpolation is strictly monotone, with endpoint reduction at −1 along an already decreasing stretch. At ordinary left endpoints g at the next column differs by 9±6 or −12±6, with the appropriate downhill side. At x=−1 the special reduction raises the forward difference to at most 18. Every vertical change there is ≤5 including the norm. Move a component toward zero preserving or decreasing the special term as in the three-column case. This leaves exactly c exempt.

## allowed.tex 505–524 / Second branch / T
The same test computes the horizontal score off A as ≥0, and ≥1 at M when j>1. In the negative strip the potentially adverse ceilings −1 at M and 3 are paid by drops 25 and 1 or 2 respectively. Beyond these columns all horizontal steps are strictly less than 24 in magnitude including interfaces. The l term supplies a transverse unit everywhere off A. At A the horizontal drop 25+z supplies two with no opposite debit, the bump changes by at most two, and at j=0 losing it gives every transverse neighbor strictly earlier. This pays q even at height zero. At a minimum of the two branches use the test from either attaining function, as all neighbor values can only decrease.

## allowed.tex 526–544 / Additional values in E
Near a special site in 8 the adjacent columns 7,9 are also regular. In three columns the distance of r(K/(2d)+1) from Kℤ exceeds 100p−1 since 1≤r≤d−1. Thus Y retains sign there and reducing a component of that sign produces an earlier neighbor. In two columns the distance from v_* exceeds 250 throughout this neighborhood so reduce l. These sites and all their neighbors have horizontal and transverse earlier neighbors with absolute changes at most three. Raising by six forces all q neighbors earlier, and the disjoint neighboring high sites lose at most one positive term with no negative ceiling. No change at c or along the axis.

## allowed.tex 546–562 / Source adjustment and Theorem 1 conclusion
All sites in radius 20p are in free strips and miss the additional sites, so a finite positive-probability event makes them high. At c the first branch is <6p, and if it attains the minimum anywhere then 5|u|−4≤10p+6+3|u|. It therefore only needs to work in the high ball, where a step toward the origin or the extra chip pays the threshold. No increment exceeds five. This gives the bound 1+128/L for the fast event and the two disjoint ordinary bounds contradict any deterministic limit. The wave is slower on that event. Exact supports already give the counterexamples for inclusion and independence variants. Together with the two sufficient cases this gives the claimed equivalence.

## allowed.tex 565–618 / Height-zero illustration
In d=2 at 3B−2 through 3B the D distances are B−2,B−1,B, all truncated to h. Thus offsets for A are 0,h,h before adding one column step and M gets h throughout. Substitution in g plus 2l gives (13,34,55),(14,47,50),(15,42,45), with the source branch absent far out by its larger slope. At 47 the left site has two earlier requests 14,38 and A has two earlier vertical neighbors 34,42. This independently checks the illustrated distinction between the bounds.
