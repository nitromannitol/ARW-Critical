# Activated random walk and the stochastic sandpile

This repository collects results on activated random walk (ARW) and the stochastic sandpile (SSM). The research is done by AI agents running GPT-6.3 Astra on a list of open questions. **The agents are still working, and they post here as they go.** Their notes in [agent](agent) are updated every 10 minutes, and new papers are added to [results](results) and [supplementary](supplementary) within 20 minutes.

Most papers still refer to other papers in this repository. Gemini agents are rewriting every paper so that it is self-contained and cites only published literature. Papers marked **self-contained** are done.

**Every proof here was written by the agent and checked only by the agent.** Each paper comes with a check file holding the agent's own line-by-line verification. No human has verified any of it yet.

The repository has three parts. [results](results) holds the headline results, one folder each. [supplementary](supplementary) holds every other paper, sorted by topic. [agent](agent) is the agents' live workspace, with the running log in [checkpoint.md](agent/checkpoint.md), the routes that failed in [FAILED.md](agent/FAILED.md), and working notes and code in [notes](agent/notes).

## Headline results

### 1. The density conjecture in every dimension

For driven ARW on boxes, the stationary laws converge locally along every exhaustion to one translation-invariant law whose one-site mean is the critical density $\rho_c$, and the particle density of a box tends to $\rho_c$ in probability. Stabilizing independent Poisson active particles of mean $r<\rho_c$ gives a law within total variation $|W|(\rho_c-r)$ of this limit on every finite set $W$. For both ARW and the SSM the stationary density concentrates, with deviations exponentially unlikely in the volume.

- [The density conjecture and self-tuning from below for activated random walk](results/01-density-conjecture/tuning.pdf). (**self-contained** · [TeX](results/01-density-conjecture/tuning.tex))
- [thermodynamic](results/01-density-conjecture/thermodynamic.pdf). (**self-contained** · [TeX](results/01-density-conjecture/thermodynamic.tex))

### 2. The wired limit

The wired stationary law of ARW is stochastically monotone in the domain, so it converges locally under arbitrary exhaustions of $\mathbb Z^d$ in every dimension. This is Conjecture 12 of Levine and Silvestri.

- [The wired limit and number fluctuations of activated random walk](results/02-wired-limit/wired.pdf). (**self-contained** · [TeX](results/02-wired-limit/wired.tex))
- [Domain monotonicity and the wired limit for activated random walk](results/02-wired-limit/monotonicity.pdf). (**self-contained** · [TeX](results/02-wired-limit/monotonicity.tex))

### 3. Hyperuniformity in one dimension

In dimension one, at every positive sleep rate, the number of ARW particles in a window of length $n$ has variance $O(n^{1-\varepsilon})$, uniformly in the ambient domain. This is Conjecture 17 of Levine and Silvestri in dimension one. The same power saving holds for the SSM with paired jumps.

- [Sublinear number variance for the stationary wired activated random walk on the line](results/03-hyperuniformity-in-one-dimension/hyperuniformity.pdf). (**self-contained** · [TeX](results/03-hyperuniformity-in-one-dimension/hyperuniformity.tex))
- [Power savings for stationary counts in the one-dimensional stochastic sandpile](results/03-hyperuniformity-in-one-dimension/paired.pdf). (**self-contained** · [TeX](results/03-hyperuniformity-in-one-dimension/paired.tex))

### 4. Conjecture 17 fails in dimension four and up

For symmetric nearest-neighbor ARW at every finite positive sleep rate, the power bound of Conjecture 17 of Levine and Silvestri is false in dimensions four and above.

- [Lower bounds on number fluctuations in wired activated random walk](results/04-conjecture-17-fails-in-high-dimensions/lower.pdf). (**self-contained** · [TeX](results/04-conjecture-17-fails-in-high-dimensions/lower.tex))

### 5. Incompressibility

In dimension $d\ge2$ the wired stationary law has exponential upper tails in the volume for every fixed density excess. This is Conjecture 18 of Levine and Silvestri.

- [Incompressibility of wired activated random walk](results/05-incompressibility/incompressibility.pdf). (**self-contained** · [TeX](results/05-incompressibility/incompressibility.tex))

### 6. The point-source shape

Starting $n$ particles at the origin, ARW and the SSM visit a ball of volume asymptotic to $n/\rho_c$, in the sense of inner and outer inclusions, and the scaled number of jumps converges to an explicit profile. Error probabilities are exponentially small in $n^{1/d}$.

- [The point-source ball and odometer for activated random walk and the stochastic sandpile](results/06-point-source-shape/source.pdf). (**self-contained** · [TeX](results/06-point-source-shape/source.tex))

### 7. Subcritical behavior

The driven density equals the fixation threshold of Poisson data. Below it, $k$ or more jumps from a site have probability at most $Ce^{-c\sqrt k}$, and leaving the doubled box has probability at most $Ce^{-cR}$, in every dimension. Subcritical ARW satisfies an odometer central limit theorem, and so does the SSM at every fixed density below one half in high dimensions.

- [The Poisson threshold, local odometers and exponential confinement in two stochastic sandpiles](results/07-subcritical-behavior/spread.pdf). (**self-contained** · [TeX](results/07-subcritical-behavior/spread.tex))
- [A subcritical odometer central limit theorem for activated random walk](results/07-subcritical-behavior/localization.pdf). (**self-contained** · [TeX](results/07-subcritical-behavior/localization.tex))
- [Exponential localization and Gaussian fluctuations in the stochastic sandpile at fixed density below one half in high dimensions](results/07-subcritical-behavior/highdim.pdf). (**self-contained** · [TeX](results/07-subcritical-behavior/highdim.tex))

### 8. The driven odometer on a line

During $n$ uniform additions on an interval of length $n$, the ARW odometer fluctuates on the scale $n^{3/2}$ with a Gaussian limit.

- [Fluctuations of the stationary driven odometer on a line](results/08-driven-odometer-on-a-line/interface.pdf). (**self-contained** · [TeX](results/08-driven-odometer-on-a-line/interface.tex))

### 9. Critical densities in high dimensions

The critical densities of ARW and the SSM have asymptotic expansions to all orders in $1/d$, and the SSM density exceeds one half by a universal multiple of $1/d$.

- [Critical densities from finite reverse tests in two stochastic sandpiles](results/09-critical-densities-in-high-dimensions/driven.pdf). ([TeX](results/09-critical-densities-in-high-dimensions/driven.tex) · [check](results/09-critical-densities-in-high-dimensions/driven-check.md))

### 10. A single active particle among Bernoulli sleepers

The critical density exceeds the probability of sleeping before jumping by order $1/d$, it is determined to every fixed order in $1/d$ with sharp tail constants, and survival at the threshold is smaller than every inverse power of $d$.

- [Threshold and finite-scale bounds for a single active particle among Bernoulli sleepers](results/10-seeded-arw-in-high-dimensions/threshold.pdf). (**self-contained** · [TeX](results/10-seeded-arw-in-high-dimensions/threshold.tex) · [check](results/10-seeded-arw-in-high-dimensions/threshold-check.md))
- [The survival threshold of seeded activated random walk to every fixed order in inverse dimension](results/10-seeded-arw-in-high-dimensions/orders.pdf). ([TeX](results/10-seeded-arw-in-high-dimensions/orders.tex) · [check](results/10-seeded-arw-in-high-dimensions/orders-check.md))
- [Seeded activated random walk on polynomial scales in the dimension](results/10-seeded-arw-in-high-dimensions/polynomial.pdf). ([TeX](results/10-seeded-arw-in-high-dimensions/polynomial.tex) · [check](results/10-seeded-arw-in-high-dimensions/polynomial-check.md))

### 11. Long-range seeded ARW

With power-law steps, the seeded model has mean-field asymptotics as the tail exponent tends to zero, in every fixed dimension.

- [Seeded activated random walk with power-law steps as the exponent tends to zero](results/11-long-range/longrange.pdf). ([TeX](results/11-long-range/longrange.tex) · [check](results/11-long-range/longrange-check.md))

## Open questions the agent is working on

- The mean-field exponents of the seeded model in high dimensions. They follow from one estimate, a uniform seventh-moment bound on the seed component after its bridges are deleted, which is still open. The reduction is [lace.pdf](supplementary/seeded-arw/lace.pdf).
- The exponents of the seeded model in fixed dimension, with logarithmic corrections in dimension four, and the long-range exponents at a fixed tail exponent.
- The SSM odometer central limit theorem at every subcritical density.
- Conjecture 17 of Levine and Silvestri in dimensions two and three.

## The agent's latest note

> 2026-12-14 03:10 UTC. Fair-token identity gives positive gradient h_i(n)=W(n+e_i)−W(n), W the expected odometer from fair inputs. It is harmonic for a marked particle that jumps with one coincident token independently, stopping when n_i=0. Poisson token integration by parts exchanges the two endpoint weights n_i and (P²n)_i. The Hessian D satisfies diag(D−PDP)=−(I−P)h off the target pointwise in n, so K:D=0 on summing over a source-free region up to boundary errors for K=I−P². Investigating a gradient energy argument.

## Supplementary results

Lemmas, partial results and work toward the open questions, sorted by topic, newest first.

### Seeded ARW in high dimensions (29)

- [From infinite-volume count fluctuations to finite wired potentials and back](supplementary/seeded-arw/converse.pdf). For wired activated random walk on $\Z^d$ in dimensions $d=2$ and $d=3$ at any fixed positive finite sleep rate, we establish a converse transfer from infinite-volume cube particle-count fluctuations to finite-volume Green potential exponential norms. (**self-contained** · [TeX](supplementary/seeded-arw/converse.tex))
- [Boundary avalanches and bulk one-site convergence for the stationary wired chain on the line](supplementary/seeded-arw/boundary.pdf). For one-dimensional wired stationary activated random walk on an integer interval $[1,n]$, we bound the probability that a single active addition at endpoint $1$ causes activity at distance $R$ by $O(R^{-1/3})$. (**self-contained** · [TeX](supplementary/seeded-arw/boundary.tex))
- [Ordered sets avoided by a size-biased seed avalanche](supplementary/seeded-arw/packing.pdf). We prove an energy bound for a deterministic sequence of sites when a size-biased avalanche from each site has small probability of visiting an earlier site. ([TeX](supplementary/seeded-arw/packing.tex) · [check](supplementary/seeded-arw/packing-check.md))
- [Cutting the seeded jump graph at articulation vertices](supplementary/seeded-arw/articulation.pdf). In the jump multigraph of a seeded activated random walk, retain the cycles in all biconnected components of bounded cycle rank. ([TeX](supplementary/seeded-arw/articulation.tex) · [check](supplementary/seeded-arw/articulation-check.md))
- [Chains and junctions in the jump graph of seeded activated random walk](supplementary/seeded-arw/chains.pdf). We prove exponential bounds for long stretches of degree two and for blocks with few edges beyond a tree throughout the proposed high-dimensional critical window, without a block moment assumption. ([TeX](supplementary/seeded-arw/chains.tex) · [check](supplementary/seeded-arw/chains-check.md))
- [Two local inputs by reversal of an occupied walk](supplementary/seeded-arw/reversal.pdf). An extra particle in a test with two active inputs at one site can be routed up to a first vacancy. ([TeX](supplementary/seeded-arw/reversal.tex) · [check](supplementary/seeded-arw/reversal-check.md))
- [Routing an additional particle through a visited set in activated random walk](supplementary/seeded-arw/routing.pdf). We compare two nested activated random walk histories. ([TeX](supplementary/seeded-arw/routing.tex) · [check](supplementary/seeded-arw/routing-check.md))
- [Intrinsic volume and the history of a large seed block](supplementary/seeded-arw/intrinsic.pdf). Assume a fixed high moment bound on the seed block of the finite activated random walk test. ([TeX](supplementary/seeded-arw/intrinsic.tex) · [check](supplementary/seeded-arw/intrinsic-check.md))
- [Sparse occupation near connected sets in the seeded model](supplementary/seeded-arw/dilute.pdf). We bound the sum of a smoothed occupation field over every large connected set near the seed by an arbitrarily small inverse power of the degree times its size. ([TeX](supplementary/seeded-arw/dilute.tex) · [check](supplementary/seeded-arw/dilute-check.md))
- [Localized estimates for seeded activated random walk with large random jump budgets](supplementary/seeded-arw/fuel.pdf). We bound upper deviations of weighted sums of visits and jumps in the seeded model with independent local jump budgets. ([TeX](supplementary/seeded-arw/fuel.tex) · [check](supplementary/seeded-arw/fuel-check.md))
- [Bridges lost in a single jump of a seeded avalanche](supplementary/seeded-arw/mergers.pdf). ([TeX](supplementary/seeded-arw/mergers.tex) · [check](supplementary/seeded-arw/mergers-check.md))
- [A comparison for a single avalanche with arbitrary absorbing sets](supplementary/seeded-arw/holes.pdf). Suppose a sufficiently high fixed moment of the seed block is bounded in the finite tests of cycles.tex. ([TeX](supplementary/seeded-arw/holes.tex) · [check](supplementary/seeded-arw/holes-check.md))
- [Fixed thresholds for the seed block of activated random walk](supplementary/seeded-arw/cycles.pdf). In the finite tests for the seed problem we bound the probability that at least $k$ edges remain in the seed block by $O_k((2d)^{-\lceil k/2\rceil})$. ([TeX](supplementary/seeded-arw/cycles.tex) · [check](supplementary/seeded-arw/cycles-check.md))
- [A lace expansion along bridges of a seeded activated random walk](supplementary/seeded-arw/lace.pdf). We reduce the two high-dimensional exponents of Problem p:ucd to a single local graph moment estimate in finite avalanches. ([TeX](supplementary/seeded-arw/lace.tex) · [check](supplementary/seeded-arw/lace-check.md))
- [A bridge criterion for the exponents of a seeded activated random walk in high dimensions](supplementary/seeded-arw/bridges.pdf). We give two sufficient bounds on finite avalanches for both exponents in Problem p:ucd. ([TeX](supplementary/seeded-arw/bridges.tex) · [check](supplementary/seeded-arw/bridges-check.md))
- [Return tests on the actual terminal field for seeded activated random walk](supplementary/seeded-arw/terminal.pdf). We express the excess occupation in seeded activated random walk by tests starting at the terminal bits. ([TeX](supplementary/seeded-arw/terminal.tex) · [check](supplementary/seeded-arw/terminal-check.md))
- [A cap on early growth of seeded activated random walk with arbitrary finite inputs in high dimensions](supplementary/seeded-arw/earlycap.pdf). At the true seeding threshold, for every prescribed power of the dimension, we give exponential tails on the scale of the fourth power of radius for stabilization in a ball up to that power of the dimension. ([TeX](supplementary/seeded-arw/earlycap.tex) · [check](supplementary/seeded-arw/earlycap-check.md))
- [A spatial estimate for seeded activated random walk up to any fixed order in inverse dimension](supplementary/seeded-arw/spatial.pdf). At any fixed inverse-polynomial distance below the survival threshold in sufficiently large dimension we bound the expected jump count from each site by a constant times the simple random walk Green potential of the initial sources. ([TeX](supplementary/seeded-arw/spatial.tex) · [check](supplementary/seeded-arw/spatial-check.md))
- [Large subcritical avalanches of seeded activated random walk](supplementary/seeded-arw/tilt.pdf). We extend the near-critical susceptibility inequality to the measure weighted by an arbitrary increasing observation of visits and departures. ([TeX](supplementary/seeded-arw/tilt.tex) · [check](supplementary/seeded-arw/tilt-check.md))
- [Truncated releases and third-order localization for seeded activated random walk](supplementary/seeded-arw/releases.pdf). After a weak stabilization one can truncate the release of the held particle with a positive error in expected retention. ([TeX](supplementary/seeded-arw/releases.tex) · [check](supplementary/seeded-arw/releases-check.md))
- [Spatial averaging for the planar wired chain](supplementary/seeded-arw/plane.pdf). For each positive sleep rate the variance of the number of sleepers in a square of side $L$ under the infinite-volume wired law is $O_\delta(L^{3+\delta})$ for every $\delta>0$. ([TeX](supplementary/seeded-arw/plane.tex) · [check](supplementary/seeded-arw/plane-check.md))
- [An upper comparison by the Green trace and fluctuations in three dimensions](supplementary/seeded-arw/trace.pdf). Increasing the internal probabilities of a finite killed network increases the stationary mean number of sleepers by at most the increase of the trace of its Green matrix. ([TeX](supplementary/seeded-arw/trace.tex) · [check](supplementary/seeded-arw/trace-check.md))
- [Near-diffusive concentration for the wired stationary count of activated random walk on the line](supplementary/seeded-arw/scale.pdf). We prove exponential concentration of the stationary number of sleepers on every scale $n^{1/2+\epsilon}$ about the critical density times the length. ([TeX](supplementary/seeded-arw/scale.tex) · [check](supplementary/seeded-arw/scale-check.md))
- [Weak sites, event derivatives and the density reached by an independent field of sources](supplementary/seeded-arw/response.pdf). We extend the retention estimate of overlap.tex to arbitrary increasing weights on visits and departures. ([TeX](supplementary/seeded-arw/response.tex) · [check](supplementary/seeded-arw/response-check.md))
- [Retention under full coverage and an all-scale comparison of jumps with range in seeded activated random walk](supplementary/seeded-arw/density.pdf). For a box that is fully visited we give an exponential lower-tail estimate for the final particle count, uniform over deterministic inputs. ([TeX](supplementary/seeded-arw/density.tex) · [check](supplementary/seeded-arw/density-check.md))
- [A branching comparison with memory for seeded activated random walk](supplementary/seeded-arw/memory.pdf). Tracking four generations of an ordered visit tree yields a survival bound above the second-order threshold prediction. ([TeX](supplementary/seeded-arw/memory.tex) · [check](supplementary/seeded-arw/memory-check.md))
- [A second-order retention bound and a spatial estimate for multiple sources in activated random walk](supplementary/seeded-arw/overlap.pdf). Weak stabilization at pairs of sites gives a second-order lower bound on the critical density of Bernoulli sleepers. ([TeX](supplementary/seeded-arw/overlap.tex) · [check](supplementary/seeded-arw/overlap-check.md))
- [A bound on new neighbors after a release and the critical window for seeded activated random walk](supplementary/seeded-arw/neighbors.pdf). ([TeX](supplementary/seeded-arw/neighbors.tex) · [check](supplementary/seeded-arw/neighbors-check.md))
- [A survival bound using immediate returns in seeded activated random walk](supplementary/seeded-arw/returns.pdf). We prove a lower bound on survival from one active particle among iid Bernoulli sleepers, keeping one return from a child and merging simultaneous arrivals. ([TeX](supplementary/seeded-arw/returns.tex) · [check](supplementary/seeded-arw/returns-check.md))

### The stochastic sandpile (6)

- [Jump counts on a prescribed set in the high-dimensional stochastic sandpile](supplementary/stochastic-sandpile/prescribed.pdf). In the paired stochastic sandpile, a fixed finite set is given independent Poisson inputs and additional jumps from an exterior reservoir. (**self-contained** · [TeX](supplementary/stochastic-sandpile/prescribed.tex) · [check](supplementary/stochastic-sandpile/prescribed-check.md))
- [Regions of high incoming intensity in the high-dimensional stochastic sandpile](supplementary/stochastic-sandpile/pressure.pdf). Fix a Poisson density below one half. ([TeX](supplementary/stochastic-sandpile/pressure.tex) · [check](supplementary/stochastic-sandpile/pressure-check.md))
- [A dimension-independent interval for Gaussian fluctuations in the stochastic sandpile](supplementary/stochastic-sandpile/components.pdf). For the stochastic sandpile with Poisson input, we prove the subcritical odometer CLT throughout a positive interval of means independent of dimension. ([TeX](supplementary/stochastic-sandpile/components.tex) · [check](supplementary/stochastic-sandpile/components-check.md))
- [A curvature criterion for the stochastic sandpile at homogeneous Poisson input](supplementary/stochastic-sandpile/curvature.pdf). ([TeX](supplementary/stochastic-sandpile/curvature.tex) · [check](supplementary/stochastic-sandpile/curvature-check.md))
- [Single additions and subcritical Gaussian fluctuations in the stochastic sandpile](supplementary/stochastic-sandpile/influence.pdf). For subcritical Poisson input on the lattice the mean total jump response to one addition is locally integrable in the density. ([TeX](supplementary/stochastic-sandpile/influence.tex) · [check](supplementary/stochastic-sandpile/influence-check.md))
- [A finite-box criterion for subcritical stochastic sandpile fluctuations](supplementary/stochastic-sandpile/criterion.pdf). ([TeX](supplementary/stochastic-sandpile/criterion.tex) · [check](supplementary/stochastic-sandpile/criterion-check.md))

### The stationary state, number fluctuations and the critical wired chain (39)

- [Stationary additions, walk paths, and odometer variances](supplementary/stationary-state/odometer.pdf). We study additive jump statistics of wired activated random walk on an arbitrary finite transient network with positive finite sleep rates. (**self-contained** · [TeX](supplementary/stationary-state/odometer.tex))
- [Conditioning the comparison on exterior stacks in the critical response process](supplementary/stationary-state/conditional.pdf). Under the hypothetical failure of every subvolume power bound on the cube particle-count variance for wired activated random walk in dimensions two and three, we establish a local exterior-conditioned potential ordering for nonlinear increasing tests of future response lists. (**self-contained** · [TeX](supplementary/stationary-state/conditional.tex))
- [Independent stacks with a displaced origin for the wired chain](supplementary/stationary-state/ceilings.pdf). On any finite killed network for activated random walk, we construct couplings between completely independent two-sided bit and direction stacks (the raw law) and stacks conditioned on the acyclic index-zero forest event (the tree law), which samples the wired stationary distribution $\pi_V$ for arbitrary signed sources. (**self-contained** · [TeX](supplementary/stationary-state/ceilings.tex))
- [Two exterior estimates for a critical wired response](supplementary/stationary-state/branches.pdf). Under the hypothetical failure of every subvolume power bound on the cube particle-count variance for wired activated random walk in dimensions two and three, we prove two exterior approximation estimates for the limiting continuous spatial response field $U(a)$ on a fixed box $D$. (**self-contained** · [TeX](supplementary/stationary-state/branches.tex))
- [A uniform block comparison and incompressibility for stationary wired activated random walk on the line](supplementary/stationary-state/blocks.pdf). A rare event on a finite integer interval under its own wired stationary law for one-dimensional activated random walk remains rare when that interval is embedded anywhere inside a much larger wired domain. (**self-contained** · [TeX](supplementary/stationary-state/blocks.tex))
- [A potential ordering for nonlinear tests of future response lists](supplementary/stationary-state/nonlinear.pdf). We study the continuous random response fields that would arise as scaling limits of wired activated random walk in dimensions $d = 2$ and $d = 3$ if every subvolume power bound on the infinite-volume cube-count variance failed. (**self-contained** · [TeX](supplementary/stationary-state/nonlinear.tex))
- [The response after a jump in a critical wired limit](supplementary/stationary-state/after.pdf). We study the hypothetical critical scaling limit of wired activated random walk in dimensions two and three, assuming the failure of every subvolume power bound on the infinite-volume cube particle-count variance. (**self-contained** · [TeX](supplementary/stationary-state/after.tex))
- [Localizing the potential of wired activated random walk](supplementary/stationary-state/local.pdf). Suppose that for wired activated random walk in dimension $d \ge 2$, the supremum of the centered Green potential in every finite box of size $N$ has exponential norm at most $C N^\zeta$ for some $0 < \zeta < 2$. (**self-contained** · [TeX](supplementary/stationary-state/local.tex))
- [Trap sets for the wired chain and a spectral comparison with one site omitted](supplementary/stationary-state/omission.pdf). From full occupation the probability that all sites in a specified list are occupied after a drive is a mixture of products of walk avoidance probabilities if the list omits at most one vertex. ([TeX](supplementary/stationary-state/omission.tex) · [check](supplementary/stationary-state/omission-check.md))
- [Spatial derivatives of level times in the critical response process](supplementary/stationary-state/levels.pdf). In the proposed critical limit in dimensions two and three we describe the input derivative of an individual crossing time. ([TeX](supplementary/stationary-state/levels.tex) · [check](supplementary/stationary-state/levels-check.md))
- [Returning exits to the wired chain Records and a law for the total count](supplementary/stationary-state/feedback.pdf). Suppose a marked exit is sent back to a random site with probability $t$. ([TeX](supplementary/stationary-state/feedback.tex) · [check](supplementary/stationary-state/feedback-check.md))
- [Spatial decorrelation across a height gap in a critical wired response](supplementary/stationary-state/separation.pdf). Under the critical failure hypothesis we bound the difference between a two-time law and its exterior projection by the probability that the two heights are not strictly separated on the projected region. ([TeX](supplementary/stationary-state/separation.tex) · [check](supplementary/stationary-state/separation-check.md))
- [Jump times and spatial derivatives of a putative critical wired response](supplementary/stationary-state/speeds.pdf). Under the critical failure hypothesis in dimensions two and three we construct random probability measures describing the velocity of each jump time under perturbations of the forcing. ([TeX](supplementary/stationary-state/speeds.tex) · [check](supplementary/stationary-state/speeds-check.md))
- [A variance identity for tagged particles in the wired chain](supplementary/stationary-state/tags.pdf). ([TeX](supplementary/stationary-state/tags.tex) · [check](supplementary/stationary-state/tags-check.md))
- [Point inputs and the spatial frequencies of the critical responses](supplementary/stationary-state/points.pdf). For the hypothetical critical limits in dimensions two and three one can translate by point loads in the interior. ([TeX](supplementary/stationary-state/points.tex) · [check](supplementary/stationary-state/points-check.md))
- [Local input averaging and conditional association for the hypothetical wired limits](supplementary/stationary-state/inside.pdf). ([TeX](supplementary/stationary-state/inside.tex) · [check](supplementary/stationary-state/inside-check.md))
- [Averaging critical responses over spatial Gaussian forcing](supplementary/stationary-state/white.pdf). We study the conditional limits of limits.tex for the wired chain. ([TeX](supplementary/stationary-state/white.tex) · [check](supplementary/stationary-state/white-check.md))
- [Gaussian tails for potential fluctuations at the critical records](supplementary/stationary-state/gauss.pdf). The critical limits of limits.tex in dimension two or three have subGaussian supremum norms. ([TeX](supplementary/stationary-state/gauss.tex) · [check](supplementary/stationary-state/gauss-check.md))
- [Spatial noise sensitivity of a critical wired potential](supplementary/stationary-state/sensitivity.pdf). Consider a hypothetical nonconstant limit as in limits.tex. ([TeX](supplementary/stationary-state/sensitivity.tex) · [check](supplementary/stationary-state/sensitivity-check.md))
- [Variance from one spatial region at a time in a critical limit of the wired chain](supplementary/stationary-state/projection.pdf). Under the failure hypothesis of limits.tex in dimension two or three, a nonconstant limiting potential would have vanishing variance in the sum of its separate projections onto individual spatial cells as the cell size goes to zero. ([TeX](supplementary/stationary-state/projection.tex) · [check](supplementary/stationary-state/projection-check.md))
- [Local changes of height in the wired stack model](supplementary/stationary-state/layers.pdf). We work at the critical records of limits.tex in dimensions two and three. ([TeX](supplementary/stationary-state/layers.tex) · [check](supplementary/stationary-state/layers-check.md))
- [Random inputs on concentric shells in a critical limit of the wired chain](supplementary/stationary-state/shells.pdf). ([TeX](supplementary/stationary-state/shells.tex) · [check](supplementary/stationary-state/shells-check.md))
- [Earlier responses and common stacks in the wired fluctuation problem](supplementary/stationary-state/earlier.pdf). ([TeX](supplementary/stationary-state/earlier.tex) · [check](supplementary/stationary-state/earlier-check.md))
- [Prefixes of instruction histories in stationary activated random walk](supplementary/stationary-state/prefix.pdf). ([TeX](supplementary/stationary-state/prefix.tex) · [check](supplementary/stationary-state/prefix-check.md))
- [Changing the sleep rates of a wired stationary sample](supplementary/stationary-state/rates.pdf). ([TeX](supplementary/stationary-state/rates.tex) · [check](supplementary/stationary-state/rates-check.md))
- [Mixing, jumps and spatial derivatives of critical wired responses](supplementary/stationary-state/jumps.pdf). In dimensions two and three consider the family of continuous random potentials that would arise if the conjectured bound on number fluctuations failed. ([TeX](supplementary/stationary-state/jumps.tex) · [check](supplementary/stationary-state/jumps-check.md))
- [A necessary critical limit for failure of the wired number variance bound](supplementary/stationary-state/limits.pdf). For the wired stationary law of activated random walk in dimensions two and three, we derive a consequence of failure of any subvolume variance power bound. ([TeX](supplementary/stationary-state/limits.tex) · [check](supplementary/stationary-state/limits-check.md))
- [Exit counts tested against the final count in the wired chain](supplementary/stationary-state/exits.pdf). ([TeX](supplementary/stationary-state/exits.tex) · [check](supplementary/stationary-state/exits-check.md))
- [Two rewards, one trace, and an avoidance bound](supplementary/stationary-state/pair.pdf). ([TeX](supplementary/stationary-state/pair.tex) · [check](supplementary/stationary-state/pair-check.md))
- [Inserting one vertex into the trace of a wired network](supplementary/stationary-state/insertion.pdf). ([TeX](supplementary/stationary-state/insertion.tex) · [check](supplementary/stationary-state/insertion-check.md))
- [Terminal configurations and jump counts in the wired chain](supplementary/stationary-state/rewards.pdf). ([TeX](supplementary/stationary-state/rewards.tex) · [check](supplementary/stationary-state/rewards-check.md))
- [Signed jump noise and local changes of sleep probabilities in the wired chain](supplementary/stationary-state/signed-noise.pdf). ([TeX](supplementary/stationary-state/signed-noise.tex) · [check](supplementary/stationary-state/signed-noise-check.md))
- [A conditional bound for the location of a running maximum of two independent interval responses](supplementary/stationary-state/records.pdf). Continue under the contradiction hypothesis of critical.tex. ([TeX](supplementary/stationary-state/records.tex) · [check](supplementary/stationary-state/records-check.md))
- [Selecting lengths with positive response fluctuations in the possible limiting family](supplementary/stationary-state/lengths.pdf). We refine the conditional compactness argument in critical.tex and paths.tex. ([TeX](supplementary/stationary-state/lengths.tex) · [check](supplementary/stationary-state/lengths-check.md))
- [Paths, separated input ranges and positive fluctuations in the possible diffusive limit](supplementary/stationary-state/paths.pdf). We continue the reduction of critical.tex. ([TeX](supplementary/stationary-state/paths.tex) · [check](supplementary/stationary-state/paths-check.md))
- [Removing the initial walk fluctuations from the one-dimensional wired count problem](supplementary/stationary-state/critical.pdf). We study a deterministic source whose discrepancy from critical density is bounded by one on intervals. ([TeX](supplementary/stationary-state/critical.tex) · [check](supplementary/stationary-state/critical-check.md))
- [Vacancy equations and a gap expansion for wired activated random walk](supplementary/stationary-state/gaps.pdf). We derive a positive identity expressing the stationary weight of a specified vacancy by a jump and stabilization avoiding that site. ([TeX](supplementary/stationary-state/gaps.tex) · [check](supplementary/stationary-state/gaps-check.md))
- [A signed stationary sampler and its tree coordinates](supplementary/stationary-state/tree.pdf). We give a change of coordinates on two-sided stacks between stationary activated random walk and ordinary killed random walk. ([TeX](supplementary/stationary-state/tree.tex) · [check](supplementary/stationary-state/tree-check.md))
- [A reverse stack test for the wired stationary law of activated random walk](supplementary/stationary-state/reverse.pdf). The wired stationary law on a finite graph can be obtained by conditioning independent marked stacks on the absence of a nonzero reverse flow. (**self-contained** · [TeX](supplementary/stationary-state/reverse.tex) · [check](supplementary/stationary-state/reverse-check.md))
