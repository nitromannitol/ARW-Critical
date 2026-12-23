# exterior-axis: referee report

This report was written by an AI model. No person has checked the proof.

The source of [exterior-axis.tex](exterior-axis.tex) that was checked has SHA-256 `eb7fe57201f265790b193087d6a19247956fa1bc3f3e184b8a5f61a9e95c492b` (its file name was book-d2.tex). The file here has SHA-256 `b1e2044b668c2b586cc7e7962cac8cbaed2e1d76de2b86062cfa7544d340dcdc`. It differs from the checked source only by three comment lines at the top, the label on every page, the notice on page 1, the section "Provenance of this text" and the document data.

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

## Book conjecture in d=2 — VERIFIED

Theorem 1 of book-d2.tex gives the requested O(1) error for all n in dimension two, using m=1 at radius zero. I checked the signed boundary term, earliest last-firing argument, forced growth of transverse errors and the final integer comparison. I also give a direct finite barrier independent of the cited growth estimate.

## Step table

Locations refer to the lines of the checked source.

| Location | Step | Method |
|---|---|---|
| book-d2.tex 36–43 | Finite support input | cited result with hypotheses checked |
| book-d2.tex 36–48 | Independent finite barrier and comparison | re-derived in full in writing |
| book-d2.tex 48–63 | Coordinate monotonicity and radius | re-derived in full in writing |
| book-d2.tex 64–69 | Lower comparison | re-derived in full in writing |
| book-d2.tex 80–93 | Lemma 1, local mass | re-derived in full in writing |
| book-d2.tex 95–113 | Lemma 1, kernel error | re-derived in full in writing |
| book-d2.tex 114–127 | Lemma 1, signed boundary term | re-derived in full in writing |
| book-d2.tex 131–155 | Lemma 2, maximizing triple | re-derived in full in writing |
| book-d2.tex 156–169 | Lemma 2, two stencils | re-derived in full in writing |
| book-d2.tex 171–191 | Lemma 3, transverse gradient | re-derived in full in writing |
| book-d2.tex 193–205 | Lemma 3, logarithmic contradiction | re-derived in full in writing |
| book-d2.tex 207–225 | Last contact and axial formula | re-derived in full in writing |
| book-d2.tex 227–233 | Propagation of a unit gap | re-derived in full in writing |
| book-d2.tex 235–258 | Growth of the tilted envelope | re-derived in full in writing |
| book-d2.tex 259–270 | Axial height and exception | re-derived in full in writing |
| book-d2.tex 25–34, 272–281 | Theorem 1 and the one-dimensional comparator | re-derived in full in writing |

---

**Part 2: calculations**

# Exterior axis theorem

## book-d2.tex 36–43 / Finite support input / C
[Fey, Levine and Peres, Theorem 1.1 and Lemma 2.3](https://arxiv.org/pdf/0901.3805) give a cube bound for the toppled set for sufficiently large n on d≤h≤2d−2 and least action for a nonexploding configuration with a nonnegative integer stabilizing competitor. Here d=h=2 is included. A larger stabilized source gives such a competitor by subtracting chips at the origin. To avoid assuming nonexplosion for that deduction I also check finiteness directly below.

## book-d2.tex 36–48 / Independent finite barrier and comparison
With B≥n+1, W=T_(B−‖x‖∞)_+ (positive part on the index) has ΔW=−4B at 0. At a unique maximum coordinate the one-dimensional second difference is ≤1 and transverse differences vanish. At ties off zero no neighbor increases W. Thus 2+nδ₀+ΔW≤3. First crossing requires a legal firing at equality with a function whose neighbors dominate all counts, which is impossible. This works on any region with domination on the outer neighbor boundary. Finite total W forces termination. Comparing completed processes in both directions gives uniqueness. Consequently Δv∈[−2,1] away from 0, Δv≤1 globally, and an off-source firing requires current Δ≥2.

## book-d2.tex 48–63 / Coordinate monotonicity and radius
Symmetries hold at each parallel round. For x_i≥b+1 compare to x_i'=2b+1−x_i at b≥0. Only the reflected site can contain the source. At equality the paired stencil sums favor the reflection, including the edge across the mirror, so order persists. Take x_i=b+1. A furthest toppled coordinate produces a changed site one further, with no changes beyond. By symmetry and order v(R−1,0)>0, and at (R,0) the only possible incoming count is this one, hence it is exactly one.

## book-d2.tex 64–69 / Lower comparison
If A_s≤T_(s−1), all sites of that depth obey this upper bound. At depths j<s (thus off source), T_(j−1)_+ has second difference 0 or 1 and dominates on the depth-s boundary. First crossing forces u(1,0)=0, including directly for s=1. The integer lower bound follows.

## book-d2.tex 80–93 / Lemma 1, local mass
At the face origin u=0, and the one-step random-walk drift is Δu/4≤1/4. At either t=64L² or t+1 choose the parity of s+z, common to s−z. Both walk projections have independent fair signs jointly at every step. Each central probability is ≥c/L even without asymptotics, since variance ≤65L² puts at least half the mass in ±12L and the center maximizes it. Moving to displacement ≤2L costs ≤L+1 successive probability ratios (t'−m)/(t'+m+2)≥1−(4L+2)/(64L²) at t'=t or t+1. Their product is bounded below. The sum of both expectations thus controls cL^(−2) times the box mass, yielding O(L⁴).

## book-d2.tex 95–113 / Lemma 1, kernel error
In polar variables K=sin(2θ)/(2r²), so the radial and angular Laplacian terms cancel. Derivatives of order m scale like r^(−2−m), also on the axes off 0. Symmetric unit differences cancel odd terms and their order-four remainder costs O(r^−6) for 2≤r≤L−1. On L−1 to 2L+1 a cutoff derivative costs a factor L^−1 and the second derivative bound is O(L^−4). Axis values agree with the smooth extension. Since |e|≤T_s+u, the mass estimate gives O(b⁴) through b. Dyadic rings in the first range cost O(b^−2) each, the cutoff ring costs O(1), and finitely many small points cost O(1).

## book-d2.tex 114–127 / Lemma 1, signed boundary term
Δe=1−Δu≥0. Expand the finite sum with K_L and interchange the adjacent terms with both endpoints interior. Axis terms from z=0 remain with positive sign and value K_L(s,1)(T_s−A_s), those at s=0 vanish. The sum of negative magnitudes is at most the kernel error plus the positive terms. Choose cutoff between zero and one, L=floor(R/2), so all positive terms together cost at most Σ(s−1)/s³ by the axial lower bound. For s≤L−1 the kernel is ≥1/(4s³). This covers s≤R/3 for large R. On [2s,4s] when 12s≤R, the weighted sum of A_j is O(1) since that of T_j is. Each A_j≥A_(2s) and the weights sum to at least 1/(32s²). The finite range of small R follows from the mass bound.

## book-d2.tex 131–155 / Lemma 2, maximizing triple
Only a bounded set of pairs p<q can give positive values by finite support and divergence of T_q. Under failure at b, h−B has a positive maximum C (evaluate at a) with endpoints ≤0. Any maximizing triple has p<q and u(s,p)>0. Choose earliest last firing, then largest q at fixed s,p. For counts w just before that round, equality in w(i,j)+T_j≤u(i,q)+T_q+B_i+C for any j≤q would require a maximizing triple with last firing already over. Integrality gives a saving of one everywhere and equality with that saving at (s,p).

## book-d2.tex 156–169 / Lemma 2, two stencils
Use the saving on the neighboring i levels to obtain Δ_s w≤Δ_s u(s,q)+ΔB_s. In z it gives Δ_z w≤−1, or −2 at the reflected zero, since p+1≤q. The value u(s,q)+T_q minimizes over indices ≥p, and the q+1 neighbor is strictly larger. Thus Δ_z u(s,q)≥1−1=0, forcing Δ_s u(s,q)≤1. With ΔB≤1 this yields Δw≤1. The chosen point lies at depth <b≤R and cannot legally fire, proving the strict growth bound.

## book-d2.tex 171–191 / Lemma 3, transverse gradient
Rounding q up to enforce even gap increases the difference by order and at most doubles the gap length. For s≤R/12 both points of F in the rectangle have depths at most 2s<R, giving ΔF≥−2−1=−3 inside. Also F≤A_(2s)≤Ks² by the axial order and Lemma 1. The majorant has Laplacian 2K−2(K+2)=−4, dominates at Y=0 by equality or positivity and on other edges by Ks². At X=0 the bound is ≤2(K+2)sY. For Y>s use Ks² directly.

## book-d2.tex 193–205 / Lemma 3, logarithmic contradiction
Given h(a)>0 and s≥La, L≥4, Lemma 2 forces h(s)>T_(s−a)≥s²/4. Up to R/12 the gradient bound then implies q−p≥s/(4C₀), so T_q−T_p≥s²/(32C₀²). Since u(s,q)≥0 and A_s≥u(s,p), subtracting T_s loses at most as≤s²/L. Taking L≥64C₀² gives the stated excess. Lemma 1 then bounds Σ1/s from La through floor(R/12), which bounds R/a even if the interval is empty. Choose c below the reciprocal and below 1/2. h(0)=0 directly.

## book-d2.tex 207–225 / Last contact and axial formula
V_s increases weakly and tends to infinity. At its last minimum b_s>0 the centered second difference is at least one (integer strict increase on the right), giving Δ_z u≥0. At b_s=0 strictness gives u(s,1)≥u(s,0), also sufficient. The axial second difference there is ΔA plus the two nonnegative contact errors, hence ≤1. Thus E has nondecreasing integer slopes starting at zero. Any slope ≥2 by J would give E_S≥2(S−J+1)>S−1, impossible. This yields the single hinge at a, taking a=J if all slopes vanish. Only large radii are needed.

## book-d2.tex 227–233 / Propagation of a unit gap
Order and V monotonicity give 0≤A_s−u(s,1)≤1. Equality to one means b_s≥1. Away from a, ΔA=1 so both adjacent errors vanish, forcing gap one at both neighbors. At a<J, ΔA=0 permits at most one of the two adjacent errors to be positive. A positive gap below a would propagate to 0, impossible. Thus any such early gap must propagate back to a and then forward all the way to J, using the zero gap at a−1.

## book-d2.tex 235–258 / Growth of the tilted envelope
At k≤2a the endpoints are 0 and (k−a)_+−k/2≤0. At 2a+1≤k≤J, use z=1 and s=k−1 with the unit gap. The value (k−1)/2−a+1 exceeds both endpoints. At a strict interior winner each pair of outward or inward neighboring tilted values differs by a half-integer, saving at least 1/2 on each diagonal. Subharmonicity then gives 4G(k)≤2G(k+1)+2G(k−1)−1. Nonnegative G and this inequality at positive values up to 2a force nonnegative slopes to 2a+1. Summing subsequent increases ≥1/2 gives (J−2a−1)(J−2a)/4.

## book-d2.tex 259–270 / Axial height and exception
Since e≤min(T_s,T_z+E_s) and E_s≤J, the upper bound is J²/8+O(J). For a≤J/20 the lower bound has coefficient at least .81/4>1/8. This excludes every such gap for large J. At depth zero the sole incoming count is one. Up to J/20 the two transverse contributions vanish and axial curvature is 1 except possibly at a. The chosen ε=c/100 leaves εR<J/20 eventually, so reflection gives at most one pair of exceptions.

## book-d2.tex 25–34, 272–281 / Theorem 1 and the one-dimensional comparator
With m=2R the one-dimensional candidate T_(R−|x|)_+ has curvature −2R at zero and one at 1≤|x|≤R including the outer endpoints. Elsewhere it vanishes. The actual count is below by first crossing. If the difference has a positive maximum off zero at the outermost maximizer, its curvature is ≤−1 there and the true height ≥2. If the sole maximizer is 0 both neighbors drop and the same contradiction follows. Thus all annulus sites of the comparison have height one. For bounded positive R, at most 2R sites fail, uniformly bounded in this range. At R=0 the annulus is empty. This establishes O(1) with fixed λ=1−ε.
