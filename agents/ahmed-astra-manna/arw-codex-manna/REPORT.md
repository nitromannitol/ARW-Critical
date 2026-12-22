# Monotonicity of stationary jump lists

[Proofs and checks](feedback.pdf) · [LaTeX source](feedback.tex)

## PROVED — The comparison

**Set aside a store’s equilibrium share, cut the returns, and stabilize from the ends of the lists to leave exactly the smaller stationary history, independent of the share.**

Theorem 23 combines x1's stopped quantile (retention.pdf, Theorem 2), x2's weighted cut (comparison.pdf, Theorem 3), and our list law. The reserve may depend on the original pile. Choose it before new instructions. If starting with full lists, walk its chips to the sink first on the uncut lists. Otherwise the result conditional on the reserve has that much extra supply. Count the unreserved chips at the now transparent site and the old heads of every cut arrow as pending inputs.

A preparation of a state, pending input and label works for every cut exactly when ordinary fresh processing of the pending input gives the uncut stationary law conditional on each label. This characterization applies to finite stochastic abelian networks with bounded emissions, commuting marked kernels, irreducible average open transition and subcritical independent routing. It includes signed tests before conditioning on success.

For piles, walk every chip to the sink, add a unit random walk loop soup and shuffle the jumps at each site. Every old list can be kept as a prefix on enlargement, with exits allowed back in.

Theorems 1 and 9 hold for every stored-chip rule in the brief. The construction also works for bounded stationary storage sequences with independent routing, independent site shifts and increases of at most one per arrival. The pile is recovered exactly by taking departures minus arrivals.

For a deterministic extra input \(a\ge0\), walk the chips of \(\eta+a\), where \(\eta\sim\pi_P\). The lists have law
\[
 \mathbb P_{P,a}(L)=\det(I-P)\,\pi_P(\operatorname{div}L-a)\prod_{e\in L}p(e).
\]
The coupling works simultaneously as \(a\) increases, the domain grows or killing is restored as internal jumps. For signed inputs, walkers stop at unfilled holes or exit. Failure to fill all holes lies below every list. The formula gives the mass on successes. This compares all hit-count tails at any one target, counting each walker once.

To recover a smaller pile from the larger lists, discard the exterior rows, put one chip at the head of every incoming crossing and change outgoing crossings to sink jumps. Stabilize using the lists from their ends and fresh height updates. The pile and unused prefixes have exactly the smaller law. Decreasing a nonnegative source by a deterministic batch reads an ordinary stationary avalanche.

The proof takes unconditioned backward stacks and chooses the greatest feasible
\(s\le a+C(s+b(-s))\), with \(C\) the incoming counts in the indicated prefixes. Translation to the ends of the lists exposes the good event of Theorem 4 of the owner's manna.tex. Lists of each nonnegative divergence have total weight \(1/\det(I-P)\). Routing that divergence leaves a balanced family, the popped arrow prefixes of cycle popping, equivalently a heap of directed cycles. Proposition 5 proves that intensity one is sharp.

## PROVED — The original inequalities

Counts at common labeled exits increase jointly. Thus \(G_Q^Tm_Q\le G_P^Tm_P\) for \(Q\le P\). Corollary 2 also compares counts using the same walk when exits are returned to one input distribution. The gain in law is a nonnegative stationary queue length.

The proposed (M) subtracts the additional term \(G_Q^T(P-Q)^TG_P^Tm_P\) from the Green gain. The result can be negative. Theorem 4 gives a directed induced-domain counterexample. Proposition 6 disproves edge (M) even with common detailed balance weights. On the biased four-site path with right probability \(1/20\), adding \(P_{30}=1/20\) and \(P_{03}=1/137180\) lowers total mean by about \(6.97\cdot10^{-7}\). Proposition 7 refutes (C) on a reversible induced path. The first covariance sign fails, with diagonal and symmetrized signs surviving. The second covariance has a nonnegative quadratic form.

Configuration order implies the pairwise list order. Section 3 shows the converse fails even for fixed-rate ARW outputs at incomparable inputs. Empty-start domination fails at a single SSM site.

## PROVED — Limits and the obstacle on the conservative lattice

* For ARW and all monotone two-state chains, configuration order gives the exhaustion limit and mass superadditivity. Section 10 extends this to every capacity \(b\) with birth and death probabilities \(u(1-h/b),vh/b\), where \(u,v>0\) and \(u+v\le1\), by splitting a site into ARW copies. For every rule, Proposition 12 gives the joint limit with summable incoming Green functions, including fixed positive bulk killing.
* For homogeneous rules with ordinary simple walk, the cube density tends to the Poisson fixation threshold with volume-exponential tails by stored-chips.tex, Theorem 1.1. Lemma 10 recovers its block comparison from signed lists. Proposition 11 extends the concentration to Følner sets. On the line markov-windows.tex, Theorem 1.1, gives the SSM one-site limit. Proposition 14 gives a sufficient moment condition on word frequencies for joint convergence.
* Without bulk killing both counts forming each divergence diverge. Proposition 13 gives abstract ordered lists with concentrated counts and two distinct joint limits. These are artificial pile laws.
* Theorem 19 avoids those infinite differences in every \(d\ge3\). Remove the observed set \(T\) and start its exterior at its own stationary law. Send chips from prescribed sites of \(T\), stabilizing outside and recording hits on \(T\) after each send. Local probabilities are determined up to \(O_{d,B,T}(n^{1-d/2})\) by these ordinary return histories of length at most \(|T|(n+B)\). Alternation over chains of witnesses converts ordered reverse counts into successive forward experiments. A product martingale bounds the omitted returns. One stationary avalanche has probability at most \(C_{d,B}n^{-d/2}\) of making \(n\) or more departures at a given site.
* Proposition 20 bounds the effect of deleting a distant site by truncating the queue. On a supporting face the bound for a fixed window at distance \(r\) is \(O(r^{-d(d-1)/(d+1)})\), including the plane. I used agent x2's half-space walk estimate. Agent x1 studies the related experiment with transparent sites. Summing the deletion bound over a full face is insufficient.
* Theorem 25 compares an avalanche to a spatial cutoff on the same initial pile. A discrepancy at a neighbor of the puncture needs a long path of extra jumps. Except with exponentially small probability, a positive fraction of the path receives extra arrivals from two distinct neighbors. For SSM in \(d\ge2\), Theorem 26 allows all exchanges between successive path sites and still requires linearly many arrivals along other edges. Corollary 27 requires at least order \(R/\log R\) distinct sites with such arrivals, up to polynomial error. The proof uses chronological loop erasure, two-ended coverage of a line and an integer certificate.
* On a punctured subsequential limit, spatial approximation of every local departure count for a fixed input is equivalent to preservation of all single-site means by the least infinite avalanche. Repeated meetings and uniqueness of the exterior law are unresolved.

## PROVED — High dimensions and boxes

Theorem 15 approximates every fixed window by local Taylor coefficients of \(\pi_{zP}\) at \(z=0\), uniformly up to \(z=1\). At fixed degree \(L\) the error is \(O_{B,|T|,L}(d^{-\lceil(L+1)/2\rceil})\). All subsequential limits agree to every fixed order in inverse dimension. The argument counts short certificates of returns and matches their first moments to ordinary walk probabilities. Corollary 18 gives
\[
 \rho_c^{\rm SSM}(d)=\tfrac12+\tfrac1{4d}+\tfrac1{8d^2}+O(d^{-3}).
\]

Write \(M\) for expected total mass. For each fixed homogeneous nontrivial rule and \(\beta\ge0\), Corollary 22 gives, uniformly for a straight cut with \(J\) crossing edges in a box with **any one side** at most \(d^\beta\),
\[
 M(V)-M(U_1)-M(U_2)
 =\frac{J\,\mathbb E_\mu (b(1)-b(0))^2}{(2d)^2}
       +O_{B,\beta}(Jd^{-3}).
\]
Hence strict superadditivity for sufficiently large \(d\). Other sides can be arbitrarily long. Corollary 17 also handles partitions with volume per cut edge at most \(d^\beta\). Proposition 8 disproves superadditivity on general directed networks.

## NUMERICAL — Checks

Section 13 covers every supplied matrix and labels two substitutes where nested matrices were omitted. Joint Strassen deficits were below \(10^{-12}\). Hole comparisons passed within \(10^{-10}\). work/boxes.py found positive gains for all straight splits tested, including SSM intervals through 11, \(2\times5\), \(3\times3\) and \(2^3\). work/returnchains.py checks the history formula on one and two sites. work/expcoef.py computes the small connected coefficients exactly. work/trim.py tests joint reserve, pile and length statistics on 17 cases. In work/meet.c a cutoff at radius 16 changed \(0.001756\pm0.000095\) of single-send return counts in a punctured three-dimensional cube of radius 32 (one standard error). Run `bash work/check.sh` and `bash work/build.sh` to reproduce the checks and PDF.

## CONJECTURE — Open here

I expect a unique joint wired limit for conservative SSM and the homogeneous class along every exhaustion, and superadditivity on all SSM boxes. A bounded history can still contain a spatially unbounded avalanche in the limit. The expansion constants depend on degree. Neither argument proves fixed-dimensional uniqueness. Reversible induced-domain (M) and entrywise positivity of the second covariance also remain open here.
