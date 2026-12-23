# self-similarity: referee report

This report was written by an AI model. No person has checked the proof.

The source of [self-similarity.tex](self-similarity.tex) that was checked has SHA-256 `0a50f9cc1aa4e5c51dace46b0bfee01af4b204739f824cbff266c68ef708cdae`. The file here has SHA-256 `c6e0a59f63d31a6ce07b462cbbfbcddee8b6199e9356576229517f7d737c20d4`. It differs from the checked source by three comment lines at the top, the label on every page, the notice on page 1, the section "Provenance of this text" and the document data. In addition: a sentence saying that the proof is adapted from an earlier unposted argument of the same project is removed, with its bibliography entry.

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

## Corner self-similarity — VERIFIED

Theorem 1 of self-similarity.tex holds for all 1≤j<M, including the hitting round and both parities. The paired comparisons use the same k and d on both cubes. For j=3 and sides 6 and 8 at k=0, the two alternative stopping conventions would still demand equality at round 12, when corresponding counts are 6 and 7.

## Step table

Locations refer to the lines of the checked source.

| Location | Step | Method |
|---|---|---|
| self-similarity.tex 19–32, 48–54 | Multiplicities and axial order | re-derived in full in writing |
| self-similarity.tex 56–70 | Lag inequality | re-derived in full in writing |
| self-similarity.tex 72–88 | Extended count and projection | re-derived in full in writing |
| self-similarity.tex 89–95 | Steps behind the comparison face | re-derived in full in writing |
| self-similarity.tex 34–46, 97–105 | Theorem 1, lower bound and inclusive time | re-derived in full in writing |
| self-similarity.tex 37–41 and main.tex 122–130, 165–166 | Stopping time readings | checked by my own computation |

---

**Part 2: calculations**

# Corner comparison

## self-similarity.tex 19–32, 48–54 / Multiplicities and axial order
A site is eligible exactly when k+Δv≥0. Symmetry by induction permits folding while counting both edges, including a repeated inward value for an odd center and a loop for an even center. To reverse order the counts must be equal and the outer one fire alone. At equality each tangential pair is ordered and the inward neighbor of the inner point is at least the tied value, while the outward neighbor of the outer point is at most that value. Thus outer eligibility implies inner eligibility. For j<M the large side is ≥3.

## self-similarity.tex 56–70 / Lag inequality
At c=j use P_s≤j−1 on every boundary point for s<τ. Else a first failure at s>0 forces lag c−1 at s−1 by integrality, followed by a firing at a and a wait at b one time later. Compare the stencils at (a,s−1) and (b,s). Tangential differences are ≤c−1, including paired zeros. The inward and outward pairs use the preceding inequality at c−1 and c+1 giving c−2 and c. At c=1 the first is exactly −1 by the even loop and the known firing. Total difference ≤2d(c−1) is canceled by the centers. Thus the later site must also fire since the surplus is unchanged.

## self-similarity.tex 72–88 / Extended count and projection
After τ increment all nonsinks (if τ infinite, do nothing). At each fixed x the comparison W has increments zero or one and dominates initially. At first excess the sites tie and W waits, hence s=t+D<τ. When x_i>h+1 both neighbors project with unchanged D or give the common sink. At h+1 the inward step raises the time by one at the same projection. This equals the even loop by the wait, and the outward neighbor projects directly, also when j=1.

## self-similarity.tex 89–95 / Steps behind the comparison face
For x_i≤h, s≥1 and the projection is 1. Outward motion preserves that projection and costs one time unit. By the lag estimate at s−1 this value is ≤P_s(a+e_i). Inward motion keeps the projection and takes time at most s+1, including either reflection. Its value is ≤P_s(a) by the wait. Thus at a proposed crossing ΔV≤ΔW≤ΔP_s, contradicting firing. This covers j=1 also (τ=1).

## self-similarity.tex 34–46, 97–105 / Theorem 1, lower bound and inclusive time
At equality on the corner block, all interior neighbor comparisons follow by induction, exterior neighbors are matched sinks, and any move entering the rest of the large cube takes a count at least as high by axial order. This covers the even loop of the smaller cube and proves V≥P up to and including τ. There D=0 so the extended count equals P through the same time. No dimension restriction was used. The previous project argument credited at 16–17 is reproduced in full and supplies no separate premise.

## self-similarity.tex 37–41 and main.tex 122–130, 165–166 / Stopping time readings / T
I tested literal alternatives by physical-grid iteration (not in this repository), keeping indices from zero at the corner. At d=2,k=0,j=3,N=8 the first small boundary count ≥3 occurs at round 7. At t=12 the corner-block site (2,2) has counts 6 and 7 on sides 6 and 8 respectively. The small boundary profile from corner to midpoint is (2,3,3) then, with maximum 3. Counts are nondecreasing, so neither a strict exceedance nor a simultaneous reach by all sites could have occurred yet. The theorem uses the maximum and a weak inequality. This is consistent with the displayed threshold and the singular site in the prose.
