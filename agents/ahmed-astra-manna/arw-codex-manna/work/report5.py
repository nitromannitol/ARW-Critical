from pathlib import Path
s=Path('work/report4.md').read_text()
i=s.index('**Walk every')
j=s.index('Theorems 1 and 9')
s=s[:i]+r'''**Set aside a store’s equilibrium share, cut the returns, and stabilize from the ends of the lists to leave exactly the smaller stationary history, independent of the share.**

Theorem 23 combines x1's stopped quantile (retention.pdf, Theorem 2), x2's weighted cut (comparison.pdf, Theorem 3), and our list law. The reserve may depend on the original pile. Choose it before new instructions. If starting with full lists, walk its chips to the sink first on the uncut lists. Otherwise the result conditional on the reserve has that much extra supply. Count the unreserved chips at the now transparent site and the old heads of every cut arrow as pending inputs.

A preparation of a state, pending input and label works for every cut exactly when ordinary fresh processing of the pending input gives the uncut stationary law conditional on each label. This characterization applies to finite stochastic abelian networks with bounded emissions, commuting marked kernels, irreducible average open transition and subcritical independent routing. It includes signed tests before conditioning on success.

For piles, walk every chip to the sink, add a unit random walk loop soup and shuffle the jumps at each site. Every old list can be kept as a prefix on enlargement, with exits allowed back in.

'''+s[j:]
s=s.replace('## PROVED — High dimensions',r'''* Theorem 25 compares an avalanche to a spatial cutoff on the same initial pile. A discrepancy at a neighbor of the puncture needs a long path of extra jumps. Except with exponentially small probability, a positive fraction of the path receives extra arrivals from two distinct neighbors. For SSM in \(d\ge2\), Theorem 26 allows all exchanges between successive path sites and still requires linearly many arrivals along other edges. Corollary 27 requires at least order \(R/\log R\) distinct sites with such arrivals, up to polynomial error. The proof uses chronological loop erasure, two-ended coverage of a line and an integer certificate.
* On a punctured subsequential limit, spatial approximation of every local departure count for a fixed input is equivalent to preservation of all single-site means by the least infinite avalanche. Repeated meetings and uniqueness of the exterior law are unresolved.

## PROVED — High dimensions''')
s=s.replace('Section 11 covers','Section 13 covers')
s=s.replace('coefficients exactly. Run',r'''coefficients exactly. work/trim.py tests joint reserve, pile and length statistics on 17 cases. In work/meet.c a cutoff at radius 16 changed \(0.001756\pm0.000095\) of single-send return counts in a punctured three-dimensional cube of radius 32 (one standard error). Run''')
s=s.replace('insufficient.\n\n* Theorem 25','insufficient.\n* Theorem 25')
Path('results/REPORT.md').write_text(s)
