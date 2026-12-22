# Wired stationary stochastic sandpiles

**PROVED for every d ≥ 8.** For each fixed finite window in the lattice, the joint distribution of the stationary heights in the window has the same limit along every exhaustion by finite domains. In the stochastic sandpile a site holding at least two chips sends two, each to an independent uniform nearest neighbor. Chips are killed only on leaving the domain. The stationary law is the unique stationary law of the chain that adds at a uniformly chosen site and stabilizes.

The two self-contained proofs give the following bounds. The two finite domains can be arbitrary sets containing the radius R neighborhood of the window, with R ≥ 2. The distance is total variation on the entire window.

| Dimension | Upper bound | Rules covered | Proof |
| --- | --- | --- | --- |
| 8 | C (log R)⁻⁴ | SSM and bounded fixed thresholds ≥ 2 | [wired-limit-dimension-eight](../../supplementary/stationary-state/wired-limit-dimension-eight.pdf), Part A, Theorem 1, [source](../../supplementary/stationary-state/wired-limit-dimension-eight.tex) |
| ≥ 9 | C R⁻¹ᐟ² | SSM and bounded stored-chip rules | [wired-limit-high-dimensions](../../supplementary/stationary-state/wired-limit-high-dimensions.pdf), Theorem 1, [source](../../supplementary/stationary-state/wired-limit-high-dimensions.tex) |

Thresholds can vary from site to site and are fixed throughout the exhaustion. A stored-chip rule of capacity b uses an irreducible chain on the heights from 0 to b. On arrival, a transition from h to k must satisfy k ≤ h+1 and sends 1+h−k chips. The chains can also vary over the lattice. The bounds depend only on the window, dimension and a common finite threshold or capacity bound.

**PROVED in the notes.** Differentiate a local probability when restoring jumps from the exterior of a smaller domain. Mark a jump entering the observation window during recursive stabilization. The successive sources form a loop-erased path and the complement is stationary. Advance that system by the entering chip and reconstruct both histories with the same marked rows. A separating cut confines the correction to sites near the window. Varying the exterior rows together gives a reciprocal weight for the number of exterior visits in the reversed walk. Partial killing occurs only during this finite comparison.

In dimension eight the ordinary first-contact bound loses its power saving. Part C of wired-limit-dimension-eight gains a logarithmic factor by finding earlier independent trials along two paths to the first contact. Parts D–I bound the effect of sites with many launches and give tests for extending a cut. Parts J–L control simultaneous failures of those tests by retaining observations in disjoint experiments and give enough opportunities for a separating cut.

**Other proved rates.** manna.pdf (not in this repository) gives C R⁻² in sufficiently large dimensions depending on the capacity bound. highd.pdf is its two-chip version. transient.pdf (not in this repository) gives the intermediate d ≥ 11 argument comparing individual edges.

**Whole-proof checks.** [the d = 8 check](../../supplementary/stationary-state/wired-limit-dimension-eight-check.md) and [the d ≥ 9 check](../../supplementary/stationary-state/wired-limit-high-dimensions-check.md) record my own checks. There has been no independent review.

**CONJECTURE for 1 ≤ d ≤ 7.** The SSM question in these dimensions remains open here. The proof for d = 8 also leaves open general stored-chip rules in that dimension. The one-site and density results in the supplied materials do not by themselves give the joint limit.
