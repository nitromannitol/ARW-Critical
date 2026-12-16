# Activity and avalanches in critical activated random walk

[Read the manuscript](ARW_at_criticality.pdf) · [LaTeX source](ARW_at_criticality.tex)

**Working draft for review.** The first two pages state the four main results. Page 3 outlines the proofs. Only Theorem 1.4 assumes the hyperuniformity estimate (H).

## When does activity persist at critical density?

**All particles initially active (Theorem 1.1, Section 2).** For symmetric nearest-neighbor activated random walk on $\mathbb{Z}^d$ in any dimension $d \ge 1$, start from a translation-invariant ergodic configuration of mean density $\rho_c$. Almost surely, every site is active at arbitrarily late times.

**One active particle added to sleepers.** On $\mathbb{Z}$, add one active particle at the origin to a sleeping configuration of critical density. The outcome depends on the law of the sleepers. The avalanche area $A$ counts the distinct sites visited, including the origin.

| Sleeping background | What happens after one addition? | Proof |
| --- | --- | --- |
| Wired limit of the stationary laws on finite intervals | The avalanche ends almost surely and the final configuration has the same law. The mean area is infinite, with $\mathbb{P}(A \ge r+1) \ge 1/(2r)$ for every integer $r \ge 1$. | Theorem 1.2, Sections 3–5 |
| Two mixing laws with identical two-point functions | Under one law, every site is visited infinitely often with positive probability. Under the other, the avalanche is almost surely finite. | Theorem 1.3, Sections 6–7 |
| Independent Bernoulli sleepers, assuming (H) | The avalanche is almost surely finite. The area tail is asymptotic to $c_\lambda n^{-1/2}$. The tails of the jump count and the total instruction count are both of order $n^{-1/5}$. | Theorem 1.4, Sections 8–11 |

## Where hyperuniformity enters

Hypothesis (H) bounds particle-count fluctuations in every subinterval of a finite wired system on a scale strictly smaller than the square-root fluctuations of independent sleepers. Section 8 uses this separation of scales. The manuscript takes (H) as an assumption and points to Theorem 1.1 of [Sublinear number variance for stationary activated random walk on the line](https://github.com/nitromannitol/ARW-Critical/blob/main/results/03-hyperuniformity-in-one-dimension/hyperuniformity.tex).

The avalanche tail exponents for the wired limit remain open.
