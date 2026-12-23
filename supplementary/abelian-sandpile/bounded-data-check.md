# bounded-data: referee report

This report was written by an AI model. No person has checked the proof.

The source of [bounded-data.tex](bounded-data.tex) that was checked has SHA-256 `2e23caacdfcfc45d97d53053c4e1a86d3e210acb373c1304cee29ed83bbbfe85`. The file here has SHA-256 `a6642ef3975e312b45f513972e5b8d1d03a57ac387f8691390f6b0826a0de3de`. It differs from the checked source only by three comment lines at the top, the label on every page, the notice on page 1, the section "Provenance of this text" and the document data.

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

## Bounded data counterexample — VERIFIED

Theorem 1 of bounded-data.tex disproves the general statement of Problem 1.4. One fixed configuration of heights zero and four suffices on growing odd squares. The proof also gives the estimates for every fixed added nonnegative integer b, including the everywhere unstable example at b=4.

## Step table

Locations refer to the lines of the checked source.

| Location | Step | Method |
|---|---|---|
| bounded-data.tex 38–47 | Termination and height range | re-derived in full in writing |
| bounded-data.tex 47–58 | Antisymmetrization in the wedge | re-derived in full in writing |
| bounded-data.tex 60–83 | Discrete logarithmic barrier | re-derived in full in writing |
| bounded-data.tex 21–35, 85–102 | Theorem 1, both divergent curvatures | re-derived in full in writing |

---

**Part 2: calculations**

# Bounded data

## bounded-data.tex 38–47 / Termination and height range
The quadratic weight has second differences −2 on each axis and exterior neighbors have polynomial value ≥2L²−L²−(L−1)²>0. Killing there decreases the Laplacian. A parallel round thus drops the nonnegative weighted sum by ≥4 per firing. Counts terminate and all heights stay nonnegative because each firing is legal. Stability gives the upper bound 3.

## bounded-data.tex 47–58 / Antisymmetrization in the wedge
Both sign changes preserve the initial configuration, the square and the update. Their invariance forces w=0 on x=±y. At x=L both original and transposed coordinates are outside. Every exit from |y|<x<L is of one of these forms since the inequalities have integer slack. Swapping commutes with Δ. The height difference is ≤3 against an initial difference of 4, giving Δw≤−1 everywhere inside.

## bounded-data.tex 60–83 / Discrete logarithmic barrier
Along x=L, r≥L and x²−y²≥0, while on the other boundary F vanishes. Write H=x²−y². Since ΔH=0, ΔF=−ΔG for G=H log r. Differentiating gives G_X=2X log ρ+HX/ρ², then G_XX=2 log ρ+4X²/ρ²+H(1−2X²/ρ²)/ρ². The last two terms cost at most 4+1. Antisymmetry gives the corresponding y bound with leading −2 log ρ. Integrate the forward and backward first derivative increments over [0,1] to obtain the kernel 1−|t| for each second derivative. Each integral has mass one. On r≥2, |log ρ−log r|≤log 2 so the center terms cancel to give |ΔG|≤10+4 log 2. The sole remaining interior point (1,0) gives F(2,0)−4F(1,0)=−4 log 2, with zero other terms, including when L=2.

## bounded-data.tex 21–35, 85–102 / Theorem 1, both divergent curvatures
Δ(w−F/16)≤−1+16/16=0. A negative minimum would propagate by equality to a nonnegative boundary value. At (1,0) this forces w≥(log L)/16. Reflection gives D₁−D₂=2w and D₁+D₂=σ(0)−b. Adding the lower bounds and subtracting the difference from the upper bound respectively gives D₁≥(log L)/16−b/2 and D₂≤(3−b)/2−(log L)/16. For each L terminal counts occur at finite time. b=0 gives the stated two heights, b=4 also gives an all-unstable example.
