# codimension-zero: referee report

This report was written by an AI model. No person has checked the proof.

The source of [codimension-zero.tex](codimension-zero.tex) that was checked has SHA-256 `a3b7b178c598052a73318efa84be62e8c7ad94f058885bc2119ad4ba5e76c6dd`. The file here has SHA-256 `8eca99ad7abe790fbf280b7a6371d7e18a2bd4339fb540c61aceffe8a5c9b119`. It differs from the checked source only by three comment lines at the top, the label on every page, the notice on page 1, the section "Provenance of this text" and the document data.

The report covered four texts. Part 1 is its verdict on this text, its remarks on the statements and its table rows for this text; quotations of the sources of the questions, the other rows, the file records and the column of links are omitted. Part 2 is the calculations of the same agent; links to files that are not in this repository are plain words. File names in the report that are not links are of files that are not in this repository. No objection or limit on this text was removed.

---

**Part 1: verdict**

## Statement fidelity

The revised paper main.tex, lines 194–197, 215–217 and 224–231, asks

[Quotation of the source omitted.]

[Quotation of the source omitted.]

[Quotation of the source omitted.]

The book source book-dimensional-reduction-conjecture.tex, lines 16–25, reads

[Quotation of the source omitted.]

The paper uses synchronous rounds, one firing at most per site and round, and sinks outside [1,N]^d. I use its folded coordinates with 1 at the center, M=ceil(N/2) at the edge and distance M+1−x to the exterior. For Problem 1.3 the domain was left to the solver. Terminal agreement on a fixed open rescaled region in each dimension for constant height 2d matches the motivation in lines 199–202. A demand for agreement at every round is substantially stronger. For 1.4 the bound is understood to be uniform in size and time for a fixed height bound. The negative answer concerns arbitrary bounded data. The sharper question for constant four remains separate.

Problem 1.2 refers to Theorem 1.1 (main.tex 109–130). Self-similarity here means the corner identity through the first time **some** boundary site on the small cube reaches j. This takes ≥ from the display and the singular site from line 166. The word “exceeds” there and a possible universal reading of “for” in the display matter. In the computation linked below, either alternative would make the identity false already for k=0. The work covers this clause only. The all-round central and terminal adjacent identities for general k and the book conjecture for d≥3 remain outside these results.

## Terminal reduction near every face — VERIFIED

Theorem 1 of codimension-zero.tex answers Problem 1.3 in the terminal sense, for every fixed d≥2 and all sufficiently large N. I checked the line solution, the central-slice input, two tilts, dimension induction and the extra stencil margin for heights.

## First dynamic discrepancy — VERIFIED

Theorem 2 proves exact reduction of heights and counts on the face regions through floor(M²/2). In the square there is no full-dimensional region of all-time deletion. It holds only on central slices. In addition to the proof I tested the formula on physical cubes through dimension four.

## Step table

Locations refer to the lines of the checked source.

| Location | Step | Method |
|---|---|---|
| codimension-zero.tex 36–43, 69–86 | Stabilization and the line solution | re-derived in full in writing |
| codimension-zero.tex 78–94 | Subharmonicity and simplex | re-derived in full in writing |
| codimension-zero.tex 92–94, 179–182, 281–290 | Center boundary and repeated deletions | cited result with hypotheses checked |
| codimension-zero.tex 96–113 | Order and single edge bound | re-derived in full in writing |
| codimension-zero.tex 114–126 | Two terminal estimates | re-derived in full in writing |
| codimension-zero.tex 130–156 | Lemma 1, tilted maxima | re-derived in full in writing |
| codimension-zero.tex 160–177 | Initial tilt in dimension two | re-derived in full in writing |
| codimension-zero.tex 179–189 | Initial tilt in higher dimensions | re-derived in full in writing |
| codimension-zero.tex 191–199 | Second tilt and integral conclusion | re-derived in full in writing |
| codimension-zero.tex 45–65, 201–207 | Theorem 1, height and volume | re-derived in full in writing |
| codimension-zero.tex 238–257 | Line dynamics through the joining index | re-derived in full in writing |
| codimension-zero.tex 257–268 | Remaining line updates and square times | re-derived in full in writing |
| codimension-zero.tex 270–290 | Squeezing by dimension and size | re-derived in full in writing |
| codimension-zero.tex 290–292 | First separation of the two lines | re-derived in full in writing |
| codimension-zero.tex 294–304 | Descending induction at the critical round | re-derived in full in writing |
| codimension-zero.tex 219–236, 306–319 | Theorem 2, extension to heights and all-time obstruction | re-derived in full in writing |
| codimension-zero.tex 219–268 | Direct full-cube simulation | checked by my own computation |

---

**Part 2: calculations**

# Face neighborhoods and time of separation

## codimension-zero.tex 36–43, 69–86 / Stabilization and the line solution
If an integer competitor w≥0 stabilizes from above (height ≤ threshold−1), at first excess of the actual count it equals the count at the firing point and dominates all neighbors, so its own height there is unstable. This also bounds time to termination by the sum of w, since each active round increments a count. In the line, P has successive outward drops b, with P(M+1)=0. Thus ΔP=−1, except −2 at a single odd center (including N=1). At an outermost positive maximum of P−U, integer values give Δ(P−U)≤−1 away from the odd center and ≤−2 if only the center maximizes. Then 2+ΔU≥2, impossible. Extending P along constant transverse columns adds only nonpositive boundary differences. This bounds every cube process and gives D≥0.

## codimension-zero.tex 78–94 / Subharmonicity and simplex
On a strict interior simplex s>0, y>0, s+Σy<M, all transverse folded values are between 2 and M−1. The designated direction has ordinary line curvature −1 even at its outer face with P(M+1)=U(exterior)=0. Stabilization gives ΔU≤−1 and hence ΔD≥0. For total at most M, s>0 implies y_i≤M−1. At s=0 even a formal y_i=M is covered by the declared zero extension.

## codimension-zero.tex 92–94, 179–182, 281–290 / Center boundary and repeated deletions / C
[Bou-Rabee, Theorem 1.1(1)](https://arxiv.org/pdf/2009.05968v2) applies to all side lengths, d≥2, constant 2d, sorted reflected coordinates with last entry 1, time ≥1. Each y_i=0 supplies such an entry after permutation, with the designated coordinate retained. The lower cube starts at 2(d−1) so the argument repeats, including on the even 2r cube. Permutations and reflections preserve counts by induction on the update. At zero both vanish and eventual stability allows passage to terminal counts. This uses only the first identity.

## codimension-zero.tex 96–113 / Order and single edge bound
Order first fails only at a tied pair. Tangential neighbors are ordered, the inner axial neighbor is at least the tied count (also for the loop or reversed pair), the farther outer one at most that count. Thus the outer point cannot fire alone. Exterior counts vanish. To break u(b)−u(b+1)≤b at b<M one must first have equality. The difference of neighbor sums is ≤(2d−2)b+(b−1)+(b+1)=2db, including b=1 where the inward comparison is 0 or −1. For b=M the line bound suffices. Hence the Laplacian difference at equality is nonpositive and the inner point cannot fire alone.

## codimension-zero.tex 114–126 / Two terminal estimates
From the zero face sum the edge bounds for b=1,...,y_i to obtain D≤T_(y_i). The polynomial (s²−|w−x|²)/(2d) is nonpositive at exterior neighbors when s is minimum exterior distance, and its Laplacian is −1. U minus it is superharmonic, with nonnegative boundary. A negative minimum would propagate along every path to the exterior. Evaluate at w=x.

## codimension-zero.tex 130–156 / Lemma 1, tilted maxima
With d≥2, the tilt costs nothing in the Laplacian. At a positive maximum on level k<K the maximizing point cannot be on a zero coordinate plane. In either sign of move the direction-1 and direction-2 values differ by an integer plus or minus α, so their absolute separation is at least α for 0<α≤1/2. Bound the larger by the corresponding next-level maximum and the smaller by that maximum minus α. Summing gives Δ²G(k)≥2α/d. Since G(0)=0 and G≥0 by a direction-1 point, the first increments stay nonnegative (at any subsequent zero the outgoing increment is ≥0). From k₀ with G>0 they increase by at least 2α/d each time. Summing increments 1 through K−k₀ yields the stated bound.

## codimension-zero.tex 160–177 / Initial tilt in dimension two
At s+y=M, s>0, both distances equal s. P=Ms−s(s−1)/2, so after dividing by M² the two upper bounds are (1−t)²/2 and t−3t²/4 up to 1/M, t=s/M. For t≤5/16 the latter increases up to 245/1024, and for larger t the former decreases from 121/512. Both endpoint numbers are below .24. The zero face costs nothing. With α=1/2, positivity by M/64 forces the final normalized maximum at least 3969/16384>.24, contradictory eventually.

## codimension-zero.tex 179–189 / Initial tilt in higher dimensions
Take K=floor(b_(d−1)M). On a transverse zero face deletion and the induction hypothesis annihilate D. Some transverse coordinate is ≤floor(K/(d−1)), giving an upper bound K²/(2(d−1)²)+O(K). The lower bound from early positivity is (63/64)²K²/(2d), strictly larger in leading coefficient since d/(d−1)² decreases from 3/4 for d≥3. This leaves D≤y₂/2 through K/64.

## codimension-zero.tex 191–199 / Second tilt and integral conclusion
L=floor(K/64) grows for fixed d. On that level even the untilted maximum is ≤L/2. For α=d/L≤1/2, positivity by L/(2d) would give ≥(1−1/(2d))²L≥9L/16. Thus D≤dy₂/L≤1/2 on the smaller simplex, forcing zero by integrality. L/(2d)≥b_(d−1)M/(128d)−O(1), enough for the stated b_d (also K=M for d=2).

## codimension-zero.tex 45–65, 201–207 / Theorem 1, height and volume
Halving b_d leaves a one-step margin since the defining sum increases by at most one, including central reflections. The designated outer sink has zero count and P there is zero. Deleting any transverse coordinate only decreases the sum and increases the allowed constant. Both stencils therefore have axial curvature −1 and zero transverse contribution, giving heights 2d−1 and 2d−3. Each of d integer intervals in 62–64 has Θ(M) entries and the sum is ≤c_d M/2. Unfolding includes a fixed open box at large N on either parity, at positive distance from the central slices. P changes by Θ(M²) across that depth.

## codimension-zero.tex 238–257 / Line dynamics through the joining index
Set h=n+i−j. Before clipping the correction floor(h/2) has incoming and outgoing slopes (0,1) for odd h and (1,0) for even h. Clipping to [0,i] leaves (0,1) exactly for odd 1≤h≤2i−1. Indeed for h≤0 the outgoing value also vanishes, for h≥2i the incoming slope is one, and for even h strictly between the endpoints neither neighboring value changes under clipping. All slopes remain in {0,1}, so precisely in those odd cases the correction cancels the −1 curvature and firing increments the correction to its n+1 value. At i=0 the expression vanishes. At j+1 it is j(j+1)/2+floor((n+1)/2), equal to min(t,floor((t+j+1)/2)) since t≥j for j≥1 and t=0 for j=0.

## codimension-zero.tex 257–268 / Remaining line updates and square times
At i=j≥1 both formulas give T_j+floor(n/2). Above j the count has an equal lower neighbor when i>t or t+i odd, precisely the increment cases for min(t,floor((t+i)/2)). In those cases the higher neighbor is at least equal, including reflection. Otherwise the lower neighbor is one less and the higher is equal or one less, so the site waits. At j=0 the sink is also equal at time zero. When n becomes 2j+1 the clipped correction equals i for i≤j+1, giving P_(j+1), and larger i use the same expression as at the new square. At M² this gives the stable formula. The two sinks at N=1 agree with the zero initial counts and the terminal check.

## codimension-zero.tex 270–290 / Squeezing by dimension and size
In constant 2d the test is exactly Δu≥0. At equality with the smaller-dimensional extension the actual Laplacian is at most its lower-dimensional counterpart since extra directions contribute at most zero. The reverse comparison to the even subcube on [1,r]^d uses an inward neighbor at distance r+1 of count ≥ the current count, sufficient to replace the even loop at equality. These comparisons start from zero, and order then lowers all but distance s to r for a lower bound. Central deletions give V_r, and deleting all but the least two then all but s bounds above by U₂ then V_M. For r=M central deletions are exact.

## codimension-zero.tex 290–292 / First separation of the two lines
The formulas coincide before r². Starting then, V_r is constant P_r(s), while V_M first increments at n=r−s+2, no later than r+1≤2r. Thus the squeeze pins every site through the preceding step.

## codimension-zero.tex 294–304 / Descending induction at the critical round
For s=r at n=1 each inward neighbor has the bound P_r(r) by retaining the other axis, and each outward neighbor has bound P_r(r−1)=P_r(r)−1 (also for r=1). This makes the update zero. For s<r the pre-update time equals the critical time for s+1. The known upper bound there is P_r(s+1), while for s−1 the line is still P_r(s−1) or the neighbor is a sink. The two remaining neighbors are bounded by P_r(s). Subtracting 4P_r(s) leaves −1. Thus the square term cannot increment and the critical time really is the first failure in all dimensions.

## codimension-zero.tex 219–236, 306–319 / Theorem 2, extension to heights and all-time obstruction
The second least distance throughout the stencil is ≥(1−c_d)M−1 while s≤c_d M+1. The critical time therefore exceeds floor(M²/2) for large M, or agreement holds forever. Transverse deletion preserves the designated coordinate. All transverse differences vanish in the stencil and designated exterior counts are zero, giving the time-dependent height formula. In d=2 retaining r>s fails by strict increase of terminal P_M in distance, and retaining s fails if r<M by the critical time. Thus all-time deletion is confined to the central slices.

## codimension-zero.tex 219–268 / Direct full-cube simulation / T
Code (not in this repository) and output (not in this repository). I enumerated physical sites with absorbing neighbors, updating all counts simultaneously from their neighbor sums, through stabilization and at least M². At every site I compared the first unequal time against the stated formula (including never). The line itself was tested against the explicit formula. All 11,290 sites passed, for N from one through 30,25,10,6 respectively in dimensions 1–4. This supplements the proof.
