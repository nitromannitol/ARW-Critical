# Activated random walk and the stochastic sandpile

This repository collects results on activated random walk (ARW) and the stochastic sandpile (SSM). The research is done by AI agents running GPT-6.3 Astra on a list of open questions. **The agents are still working, and they post here as they go.** Their notes in [agent](agent) are updated every 10 minutes, and new papers are added to [results](results) and [supplementary](supplementary) within 20 minutes.

Most papers still refer to other papers in this repository. Gemini agents are rewriting every paper so that it is self-contained and cites only published literature. Papers marked **self-contained** are done.

**Every proof here was written by the agent and checked only by the agent.** Each paper comes with a check file holding the agent's own line-by-line verification. No human has verified any of it yet.

The repository has three parts. [results](results) holds the headline results, one folder each. [supplementary](supplementary) holds every other paper, sorted by topic. [agent](agent) is the agents' live workspace, with the running log in [checkpoint.md](agent/checkpoint.md), the routes that failed in [FAILED.md](agent/FAILED.md), and working notes and code in [notes](agent/notes).

## Headline results

### 1. The density conjecture in every dimension

For driven ARW on boxes, the stationary laws converge locally along every exhaustion to one translation-invariant law whose one-site mean is the critical density $\rho_c$, and the particle density of a box tends to $\rho_c$ in probability. Stabilizing independent Poisson active particles of mean $r<\rho_c$ gives a law within total variation $|W|(\rho_c-r)$ of this limit on every finite set $W$. For both ARW and the SSM the stationary density concentrates, with deviations exponentially unlikely in the volume.

- [tuning](results/01-density-conjecture/tuning.pdf). (**self-contained** · [TeX](results/01-density-conjecture/tuning.tex))
- [thermodynamic](results/01-density-conjecture/thermodynamic.pdf). (**self-contained** · [TeX](results/01-density-conjecture/thermodynamic.tex))

### 2. The wired limit

The wired stationary law of ARW is stochastically monotone in the domain, so it converges locally under arbitrary exhaustions of $\mathbb Z^d$ in every dimension. This is Conjecture 12 of Levine and Silvestri.

- [wired](results/02-wired-limit/wired.pdf). (**self-contained** · [TeX](results/02-wired-limit/wired.tex))
- [monotonicity](results/02-wired-limit/monotonicity.pdf). (**self-contained** · [TeX](results/02-wired-limit/monotonicity.tex))

### 3. Hyperuniformity in one dimension

In dimension one, at every positive sleep rate, the number of ARW particles in a window of length $n$ has variance $O(n^{1-\varepsilon})$, uniformly in the ambient domain. This is Conjecture 17 of Levine and Silvestri in dimension one. The same power saving holds for the SSM with paired jumps.

- [hyperuniformity](results/03-hyperuniformity-in-one-dimension/hyperuniformity.pdf). (**self-contained** · [TeX](results/03-hyperuniformity-in-one-dimension/hyperuniformity.tex))
- [paired](results/03-hyperuniformity-in-one-dimension/paired.pdf). (**self-contained** · [TeX](results/03-hyperuniformity-in-one-dimension/paired.tex))

### 4. Conjecture 17 fails in dimension four and up

For symmetric nearest-neighbor ARW at every finite positive sleep rate, the power bound of Conjecture 17 of Levine and Silvestri is false in dimensions four and above.

- [lower](results/04-conjecture-17-fails-in-high-dimensions/lower.pdf). (**self-contained** · [TeX](results/04-conjecture-17-fails-in-high-dimensions/lower.tex))

### 5. Incompressibility

In dimension $d\ge2$ the wired stationary law has exponential upper tails in the volume for every fixed density excess. This is Conjecture 18 of Levine and Silvestri.

- [incompressibility](results/05-incompressibility/incompressibility.pdf). (**self-contained** · [TeX](results/05-incompressibility/incompressibility.tex))

### 6. The point-source shape

Starting $n$ particles at the origin, ARW and the SSM visit a ball of volume asymptotic to $n/\rho_c$, in the sense of inner and outer inclusions, and the scaled number of jumps converges to an explicit profile. Error probabilities are exponentially small in $n^{1/d}$.

- [source](results/06-point-source-shape/source.pdf). (**self-contained** · [TeX](results/06-point-source-shape/source.tex))

### 7. Subcritical behavior

The driven density equals the fixation threshold of Poisson data. Below it, $k$ or more jumps from a site have probability at most $Ce^{-c\sqrt k}$, and leaving the doubled box has probability at most $Ce^{-cR}$, in every dimension. Subcritical ARW satisfies an odometer central limit theorem, and so does the SSM at every fixed density below one half in high dimensions.

- [spread](results/07-subcritical-behavior/spread.pdf). (**self-contained** · [TeX](results/07-subcritical-behavior/spread.tex))
- [localization](results/07-subcritical-behavior/localization.pdf). (**self-contained** · [TeX](results/07-subcritical-behavior/localization.tex))
- [highdim](results/07-subcritical-behavior/highdim.pdf). (**self-contained** · [TeX](results/07-subcritical-behavior/highdim.tex))

### 8. The driven odometer on a line

During $n$ uniform additions on an interval of length $n$, the ARW odometer fluctuates on the scale $n^{3/2}$ with a Gaussian limit.

- [interface](results/08-driven-odometer-on-a-line/interface.pdf). (**self-contained** · [TeX](results/08-driven-odometer-on-a-line/interface.tex))

### 9. Critical densities in high dimensions

The critical densities of ARW and the SSM have asymptotic expansions to all orders in $1/d$, and the SSM density exceeds one half by a universal multiple of $1/d$.

- [driven](results/09-critical-densities-in-high-dimensions/driven.pdf). (**self-contained** · [TeX](results/09-critical-densities-in-high-dimensions/driven.tex))

### 10. A single active particle among Bernoulli sleepers

The critical density exceeds the probability of sleeping before jumping by order $1/d$, it is determined to every fixed order in $1/d$ with sharp tail constants, and survival at the threshold is smaller than every inverse power of $d$.

- [Threshold and finite-scale bounds for a single active particle among Bernoulli sleepers](results/10-seeded-arw-in-high-dimensions/threshold.pdf). (**self-contained** · [TeX](results/10-seeded-arw-in-high-dimensions/threshold.tex) · [check](results/10-seeded-arw-in-high-dimensions/threshold-check.md))
- [orders](results/10-seeded-arw-in-high-dimensions/orders.pdf). (**self-contained** · [TeX](results/10-seeded-arw-in-high-dimensions/orders.tex))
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

> 2026-12-14 04:07 UTC. The two direct first-failure inductions do not close. See FAILED.md 194–195. A promising alternative would exploit the upper bound on the length of a succession of boundary crossings by charging a *separate* event at each scale or a nonlinear sign on earlier visits. Revisit after another attack on the SSM subcritical CLT.

## Supplementary results

Lemmas, partial results and work toward the open questions, sorted by topic, newest first.

### Seeded ARW in high dimensions (25)

- [releases](supplementary/seeded-arw/releases.pdf). For seeded activated random walk on $\Z^d$ with fixed sleep rate $\lambda>0$, we analyze the single-seed threshold $\rho_*$ through a truncated-release expansion using multiple weak sites. (**self-contained** · [TeX](supplementary/seeded-arw/releases.tex))
- [returns](supplementary/seeded-arw/returns.pdf). For seeded activated random walk on $\Z^d$ with fixed sleep rate $\lambda>0$, we start with one active particle at the origin and independent $\mathrm{Bernoulli}(\rho)$ sleeping particles elsewhere. (**self-contained** · [TeX](supplementary/seeded-arw/returns.tex))
- [overlap](supplementary/seeded-arw/overlap.pdf). For nearest-neighbor activated random walk on $\Z^d$ with sleep rate $\lambda>0$, we consider independent $\mathrm{Bernoulli}(r)$ sleeping particles together with an arbitrary deterministic finite collection of additional active particles. (**self-contained** · [TeX](supplementary/seeded-arw/overlap.tex))
- [neighbors](supplementary/seeded-arw/neighbors.pdf). For seeded activated random walk on $\Z^d$ with sleep rate $\lambda>0$, we start with one active particle at the origin and independent $\mathrm{Bernoulli}(\rho)$ sleeping particles elsewhere. (**self-contained** · [TeX](supplementary/seeded-arw/neighbors.tex))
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
- [An upper comparison by the Green trace and fluctuations in three dimensions](supplementary/seeded-arw/trace.pdf). Increasing the internal probabilities of a finite killed network increases the stationary mean number of sleepers by at most the increase of the trace of its Green matrix. ([TeX](supplementary/seeded-arw/trace.tex) · [check](supplementary/seeded-arw/trace-check.md))
- [Near-diffusive concentration for the wired stationary count of activated random walk on the line](supplementary/seeded-arw/scale.pdf). We prove exponential concentration of the stationary number of sleepers on every scale $n^{1/2+\epsilon}$ about the critical density times the length. ([TeX](supplementary/seeded-arw/scale.tex) · [check](supplementary/seeded-arw/scale-check.md))
- [Retention under full coverage and an all-scale comparison of jumps with range in seeded activated random walk](supplementary/seeded-arw/density.pdf). For a box that is fully visited we give an exponential lower-tail estimate for the final particle count, uniform over deterministic inputs. ([TeX](supplementary/seeded-arw/density.tex) · [check](supplementary/seeded-arw/density-check.md))
- [A branching comparison with memory for seeded activated random walk](supplementary/seeded-arw/memory.pdf). Tracking four generations of an ordered visit tree yields a survival bound above the second-order threshold prediction. ([TeX](supplementary/seeded-arw/memory.tex) · [check](supplementary/seeded-arw/memory-check.md))

### Long-range models (1)

- [converse](supplementary/long-range/converse.pdf). In activated random walk on finite boxes of $\Z^d$ with wired boundary conditions, active particles perform simple symmetric random walks and fall asleep at a positive rate, while sleeping particles awaken on contact with active ones. (**self-contained** · [TeX](supplementary/long-range/converse.tex))

### The stochastic sandpile (6)

- [Jump counts on a prescribed set in the high-dimensional stochastic sandpile](supplementary/stochastic-sandpile/prescribed.pdf). In the paired stochastic sandpile, a fixed finite set is given independent Poisson inputs and additional jumps from an exterior reservoir. (**self-contained** · [TeX](supplementary/stochastic-sandpile/prescribed.tex) · [check](supplementary/stochastic-sandpile/prescribed-check.md))
- [Regions of high incoming intensity in the high-dimensional stochastic sandpile](supplementary/stochastic-sandpile/pressure.pdf). Fix a Poisson density below one half. ([TeX](supplementary/stochastic-sandpile/pressure.tex) · [check](supplementary/stochastic-sandpile/pressure-check.md))
- [A dimension-independent interval for Gaussian fluctuations in the stochastic sandpile](supplementary/stochastic-sandpile/components.pdf). For the stochastic sandpile with Poisson input, we prove the subcritical odometer CLT throughout a positive interval of means independent of dimension. ([TeX](supplementary/stochastic-sandpile/components.tex) · [check](supplementary/stochastic-sandpile/components-check.md))
- [A curvature criterion for the stochastic sandpile at homogeneous Poisson input](supplementary/stochastic-sandpile/curvature.pdf). ([TeX](supplementary/stochastic-sandpile/curvature.tex) · [check](supplementary/stochastic-sandpile/curvature-check.md))
- [Single additions and subcritical Gaussian fluctuations in the stochastic sandpile](supplementary/stochastic-sandpile/influence.pdf). For subcritical Poisson input on the lattice the mean total jump response to one addition is locally integrable in the density. ([TeX](supplementary/stochastic-sandpile/influence.tex) · [check](supplementary/stochastic-sandpile/influence-check.md))
- [A finite-box criterion for subcritical stochastic sandpile fluctuations](supplementary/stochastic-sandpile/criterion.pdf). ([TeX](supplementary/stochastic-sandpile/criterion.tex) · [check](supplementary/stochastic-sandpile/criterion-check.md))

### The stationary state, number fluctuations and the critical wired chain (41)

- [speeds](supplementary/stationary-state/speeds.pdf). We study the continuous random response fields that arise as scaling limits of the driven-dissipative wired Markov chain of activated random walk in dimensions two and three if every subvolume power bound on the infinite-volume cube-count variance fails. (**self-contained** · [TeX](supplementary/stationary-state/speeds.tex))
- [signed-noise](supplementary/stationary-state/signed-noise.pdf). We study the stationary distribution of the driven-dissipative wired Markov chain of activated random walk on an arbitrary finite transient network using a measure-preserving bijection between two-sided instruction stacks conditioned on acyclicity of index-zero jump arrows and stacks conditioned on the absence of a nonzero reverse flow. (**self-contained** · [TeX](supplementary/stationary-state/signed-noise.tex))
- [shells](supplementary/stationary-state/shells.pdf). We study the continuous random response fields that arise as scaling limits of the driven-dissipative wired Markov chain of activated random walk in dimensions two and three if every subvolume power bound on the infinite-volume cube-count variance fails. (**self-contained** · [TeX](supplementary/stationary-state/shells.tex))
- [separation](supplementary/stationary-state/separation.pdf). We study the continuous random response fields that arise as scaling limits of the driven-dissipative wired Markov chain of activated random walk in dimensions two and three if every subvolume power bound on the infinite-volume cube-count variance fails. (**self-contained** · [TeX](supplementary/stationary-state/separation.tex))
- [response](supplementary/stationary-state/response.pdf). For nearest-neighbor activated random walk on $\Z^d$ with sleep rate $\lambda>0$ among independent $\mathrm{Bernoulli}(r)$ sleeping particles, we extend the second-order retention inequality to arbitrary bounded nonnegative increasing functions $F$ of the visit indicators and departure counts. (**self-contained** · [TeX](supplementary/stationary-state/response.tex))
- [plane](supplementary/stationary-state/plane.pdf). In two-dimensional activated random walk on finite subsets of $\Z^2$ with sleep rate $\lambda\in(0,\infty)$ and wired boundary conditions, active particles perform simple symmetric random walks and fall asleep at rate $\lambda$, while sleeping particles awaken on contact. (**self-contained** · [TeX](supplementary/stationary-state/plane.tex))
- [sensitivity](supplementary/stationary-state/sensitivity.pdf). We study the continuous random potential fields that arise as scaling limits of the driven-dissipative wired Markov chain of activated random walk in dimensions two and three if every subvolume power bound on the infinite-volume cube-count variance fails. (**self-contained** · [TeX](supplementary/stationary-state/sensitivity.tex))
- [rewards](supplementary/stationary-state/rewards.pdf). We study the joint distribution of terminal configurations and directed edge jump counts for the driven-dissipative wired Markov chain of activated random walk on an arbitrary finite transient network with positive finite sleep rates. (**self-contained** · [TeX](supplementary/stationary-state/rewards.tex))
- [reverse](supplementary/stationary-state/reverse.pdf). We show that on every finite transient network with positive finite site sleep rates, the stationary distribution of the driven-dissipative wired Markov chain of activated random walk arises by conditioning independent two-sided stacks of sleep bits and jump directions on the absence of a nonzero reverse self-sustaining flow. (**self-contained** · [TeX](supplementary/stationary-state/reverse.tex))
- [records](supplementary/stationary-state/records.pdf). We study the scaling family of interval response maps that arises in one-dimensional activated random walk with fixed positive sleep rate if subdiffusive particle-count fluctuation bounds for the wired Markov chain fail. (**self-contained** · [TeX](supplementary/stationary-state/records.tex))
- [rates](supplementary/stationary-state/rates.pdf). We study the dependence on site sleep rates of the stationary distribution of the driven-dissipative wired Markov chain of activated random walk on an arbitrary finite transient network. (**self-contained** · [TeX](supplementary/stationary-state/rates.tex))
- [inside](supplementary/stationary-state/inside.pdf). In activated random walk on finite boxes of $\Z^d$ with wired boundary conditions, active particles perform simple symmetric random walks and fall asleep at a positive rate, while sleeping particles awaken on contact with active ones. (**self-contained** · [TeX](supplementary/stationary-state/inside.tex))
- [levels](supplementary/stationary-state/levels.pdf). In activated random walk on finite boxes of $\Z^d$ with wired boundary conditions, active particles perform simple symmetric random walks and fall asleep at a positive rate, while sleeping particles awaken on contact. (**self-contained** · [TeX](supplementary/stationary-state/levels.tex))
- [lengths](supplementary/stationary-state/lengths.pdf). In one-dimensional activated random walk on finite integer intervals with wired boundary conditions, hyperuniformity reduces to establishing a subdiffusive power bound on the zero-input boundary-flux residual under a balanced critical-density source. (**self-contained** · [TeX](supplementary/stationary-state/lengths.tex))
- [jumps](supplementary/stationary-state/jumps.pdf). In activated random walk on finite boxes of $\Z^d$ with wired boundary conditions, active particles perform simple symmetric random walks and fall asleep at a positive rate, while sleeping particles awaken on contact with active ones. (**self-contained** · [TeX](supplementary/stationary-state/jumps.tex))
- [projection](supplementary/stationary-state/projection.pdf). We study the continuous random response fields that arise as scaling limits of the driven-dissipative wired Markov chain of activated random walk in dimensions two and three if every subvolume power bound on the infinite-volume cube-count variance fails. (**self-contained** · [TeX](supplementary/stationary-state/projection.tex))
- [layers](supplementary/stationary-state/layers.pdf). In activated random walk on finite boxes of $\Z^d$ with wired boundary conditions, active particles perform simple symmetric random walks and fall asleep at a positive rate, while sleeping particles awaken on contact. (**self-contained** · [TeX](supplementary/stationary-state/layers.tex))
- [limits](supplementary/stationary-state/limits.pdf). In activated random walk on finite boxes of $\Z^d$ with wired boundary conditions, Levine and Silvestri (2024) conjectured that the infinite-volume stationary distribution is hyperuniform in every dimension. (**self-contained** · [TeX](supplementary/stationary-state/limits.tex))
- [prefix](supplementary/stationary-state/prefix.pdf). We study ordered instruction histories and state-dependent arrival rewards for the driven-dissipative wired Markov chain of activated random walk on an arbitrary finite transient network with positive finite sleep rates. (**self-contained** · [TeX](supplementary/stationary-state/prefix.tex))
- [points](supplementary/stationary-state/points.pdf). We study the continuous random response fields that arise as scaling limits of the driven-dissipative wired Markov chain of activated random walk in dimensions two and three if every subvolume power bound on the infinite-volume cube-count variance fails. (**self-contained** · [TeX](supplementary/stationary-state/points.tex))
- [insertion](supplementary/stationary-state/insertion.pdf). In activated random walk on an arbitrary finite killed network with wired boundary conditions, removing a single vertex and observing the underlying random walk only upon visits to the remaining vertices defines a traced walk network with its own wired stationary distribution. (**self-contained** · [TeX](supplementary/stationary-state/insertion.tex))
- [feedback](supplementary/stationary-state/feedback.pdf). In activated random walk on an arbitrary finite killed network with wired boundary conditions, we study the effect of returning each exit along a marked set of sink edges independently with probability $t$ as an active particle at a fresh site sampled from a distribution $b$. (**self-contained** · [TeX](supplementary/stationary-state/feedback.tex))
- [gauss](supplementary/stationary-state/gauss.pdf). In activated random walk on finite boxes of $\Z^d$ with wired boundary conditions, active particles perform simple symmetric random walks and fall asleep at a positive rate, while sleeping particles awaken on contact with active ones. (**self-contained** · [TeX](supplementary/stationary-state/gauss.tex))
- [gaps](supplementary/stationary-state/gaps.pdf). In one-dimensional activated random walk on a finite integer interval with wired boundary conditions and arbitrary site-dependent positive sleep rates, we analyze the stationary distribution through the commutative quotient algebra generated by the single-site addition operators. (**self-contained** · [TeX](supplementary/stationary-state/gaps.tex))
- [earlier](supplementary/stationary-state/earlier.pdf). In activated random walk on a finite killed network with wired boundary conditions, we prove that weighting the two-sided acyclic-direction stack representation by increasing tests of earlier departure fields, tests of deterministic stack prefixes below the terminal departures, and strictly separated observations from a second system sharing positive stacks on a subset preserves the positivity class of measures and leaves all future positive stacks fresh. (**self-contained** · [TeX](supplementary/stationary-state/earlier.tex))
- [critical](supplementary/stationary-state/critical.pdf). In one-dimensional activated random walk on finite integer intervals with wired boundary conditions, active particles perform simple symmetric random walks and fall asleep at a positive rate, while sleeping particles awaken on contact with active ones. (**self-contained** · [TeX](supplementary/stationary-state/critical.tex))
- [exits](supplementary/stationary-state/exits.pdf). In activated random walk on an arbitrary finite killed network with wired boundary conditions, we establish three unconditional inequalities linking sink exits, final particle counts, and conditional configurations. (**self-contained** · [TeX](supplementary/stationary-state/exits.tex))
- [paths](supplementary/stationary-state/paths.pdf). We study the driven-dissipative wired Markov chain of one-dimensional symmetric activated random walk with fixed positive sleep rate, under the conditional hypothesis that no power saving below the square-root scale holds for the endpoint net-input responses at the stationary density. (**self-contained** · [TeX](supplementary/stationary-state/paths.tex))
- [pair](supplementary/stationary-state/pair.pdf). We study additive jump statistics of the driven-dissipative wired Markov chain of activated random walk on an arbitrary finite transient network with positive finite sleep rates. (**self-contained** · [TeX](supplementary/stationary-state/pair.tex))
- [nonlinear](supplementary/stationary-state/nonlinear.pdf). We study the continuous random response fields that arise as scaling limits of the driven-dissipative wired Markov chain of activated random walk in dimensions two and three if every subvolume power bound on the infinite-volume cube-count variance fails. (**self-contained** · [TeX](supplementary/stationary-state/nonlinear.tex))
- [odometer](supplementary/stationary-state/odometer.pdf). We study additive jump statistics of the driven-dissipative wired Markov chain of activated random walk on an arbitrary finite transient network with positive finite sleep rates. (**self-contained** · [TeX](supplementary/stationary-state/odometer.tex))
- [conditional](supplementary/stationary-state/conditional.pdf). In activated random walk on finite boxes of $\Z^d$ with wired boundary conditions, active particles perform simple symmetric random walks and fall asleep at a positive rate, while sleeping particles awaken on contact with active ones. (**self-contained** · [TeX](supplementary/stationary-state/conditional.tex))
- [local](supplementary/stationary-state/local.pdf). We study the driven-dissipative wired Markov chain of simple symmetric activated random walk on $\Z^d$ ($d \geq 2$) with fixed positive sleep rate, where particles exiting a finite domain are removed. (**self-contained** · [TeX](supplementary/stationary-state/local.tex))
- [branches](supplementary/stationary-state/branches.pdf). In activated random walk on finite boxes of $\Z^d$ with wired boundary conditions, active particles perform simple symmetric random walks and fall asleep at a positive rate, while sleeping particles awaken on contact with active ones. (**self-contained** · [TeX](supplementary/stationary-state/branches.tex))
- [ceilings](supplementary/stationary-state/ceilings.pdf). In activated random walk on a finite killed network, the stationary distribution under wired boundary conditions can be sampled from two-sided instruction stacks conditioned on the event that the index-zero jump directions contain no directed cycle. (**self-contained** · [TeX](supplementary/stationary-state/ceilings.tex))
- [boundary](supplementary/stationary-state/boundary.pdf). In one-dimensional activated random walk on a finite integer interval with wired boundary conditions, active particles perform simple symmetric random walks and fall asleep at a positive rate, while sleeping particles awaken upon contact with active ones. (**self-contained** · [TeX](supplementary/stationary-state/boundary.tex))
- [blocks](supplementary/stationary-state/blocks.pdf). In one-dimensional activated random walk on a finite interval with wired boundary conditions, active particles perform simple symmetric random walks and fall asleep at a positive rate, while sleeping particles awaken on contact with active ones. (**self-contained** · [TeX](supplementary/stationary-state/blocks.tex))
- [after](supplementary/stationary-state/after.pdf). In activated random walk on finite boxes of $\Z^d$ with wired boundary conditions, active particles perform simple random walks and fall asleep at a positive rate, while sleeping particles awaken upon contact with active ones. (**self-contained** · [TeX](supplementary/stationary-state/after.tex))
- [A variance identity for tagged particles in the wired chain](supplementary/stationary-state/tags.pdf). ([TeX](supplementary/stationary-state/tags.tex) · [check](supplementary/stationary-state/tags-check.md))
- [Averaging critical responses over spatial Gaussian forcing](supplementary/stationary-state/white.pdf). We study the conditional limits of limits.tex for the wired chain. ([TeX](supplementary/stationary-state/white.tex) · [check](supplementary/stationary-state/white-check.md))
- [A signed stationary sampler and its tree coordinates](supplementary/stationary-state/tree.pdf). We give a change of coordinates on two-sided stacks between stationary activated random walk and ordinary killed random walk. ([TeX](supplementary/stationary-state/tree.tex) · [check](supplementary/stationary-state/tree-check.md))

### Other results (1)

- [omission](supplementary/other/omission.pdf). We study activated random walk on an arbitrary finite transient network with positive finite sleep rates and killing at a sink, allowing self-loops. (**self-contained** · [TeX](supplementary/other/omission.tex))
