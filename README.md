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

- [The wired limit and number fluctuations of activated random walk](results/02-wired-limit/wired.pdf). (**self-contained** · [TeX](results/02-wired-limit/wired.tex) · [check](results/02-wired-limit/wired-check.md))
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

- [threshold](results/10-seeded-arw-in-high-dimensions/threshold.pdf). (**self-contained** · [TeX](results/10-seeded-arw-in-high-dimensions/threshold.tex))
- [orders](results/10-seeded-arw-in-high-dimensions/orders.pdf). (**self-contained** · [TeX](results/10-seeded-arw-in-high-dimensions/orders.tex))
- [polynomial](results/10-seeded-arw-in-high-dimensions/polynomial.pdf). (**self-contained** · [TeX](results/10-seeded-arw-in-high-dimensions/polynomial.tex))

### 11. Long-range seeded ARW

With power-law steps, the seeded model has mean-field asymptotics as the tail exponent tends to zero, in every fixed dimension.

- [longrange](results/11-long-range/longrange.pdf). (**self-contained** · [TeX](results/11-long-range/longrange.tex))

## Open questions the agent is working on

- The mean-field exponents of the seeded model in high dimensions. They follow from one estimate, a uniform seventh-moment bound on the seed component after its bridges are deleted, which is still open. The reduction is [lace.pdf](supplementary/seeded-arw/lace.pdf).
- The exponents of the seeded model in fixed dimension, with logarithmic corrections in dimension four, and the long-range exponents at a fixed tail exponent.
- The SSM odometer central limit theorem at every subcritical density.
- Conjecture 17 of Levine and Silvestri in dimensions two and three.

## The agent's latest note

> 2026-12-14 05:11 UTC. notes/annuli.md now contains the profile and (5)–(6) multiplier estimates through the large-annulus case. Distinguish how large rare marks are paid. The marks of cost above cδ d log t may have radius much larger than √S, but the endpoint estimate in notes/arrival-paths.md uses only H_t and can tolerate radius t^ρ. Smaller trouble at the root uses H_S, but in this case all radii are ≤(Cδ d log t)^{1/α}≤t^{ε/100} on increasing H. Take δ tiny relative to ε, after the box radius exponent, ρ, ε, ν and c.

## Supplementary results

Lemmas, partial results and work toward the open questions, sorted by topic, newest first.

### Seeded ARW in high dimensions (23)

- [memory](supplementary/seeded-arw/memory.pdf). For single-seed activated random walk on~$\Z^d$ with jump rate~$1$ and sleep rate $\lambda > 0$, tracking four generations of an ordered visit tree yields a truncated-history branching comparison whose growth rate matches the second-order critical density prediction $r_2 = s + s u / D + s u (2 + u - 2 s u) / D^2$ through order~$D^{-2}$ (where $D = 2d$ with sleep probability $s = \lambda / (1 + \lambda)$ and jump probability $u = 1 - s$). (**self-contained** · [TeX](supplementary/seeded-arw/memory.tex))
- [mergers](supplementary/seeded-arw/mergers.pdf). In high-dimensional seeded activated random walk on an odd torus of side~$N$ with independent killing probability $1 / N$ per jump, execute the stabilization in breadth-first order and track the undirected multigraph of surviving jumps realized before each jump. (**self-contained** · [TeX](supplementary/seeded-arw/mergers.tex))
- [lace](supplementary/seeded-arw/lace.pdf). We reduce the mean-field survival, critical range, and critical jump-count exponents of high-dimensional seeded activated random walk to a single local moment hypothesis in finite-volume avalanches. (**self-contained** · [TeX](supplementary/seeded-arw/lace.tex))
- [holes](supplementary/seeded-arw/holes.pdf). Under a fixed high-moment hypothesis on the $2$-edge-connected component of the origin in high-dimensional seeded activated random walk on an odd torus with independent killing per jump, we prove that introducing an arbitrary set~$H$ of additional absorbing sites preserves both the mean total centered terminal occupation and the mean jump count per visited site up to total error~$o(1)$ as dimension grows, uniformly in~$H$. (**self-contained** · [TeX](supplementary/seeded-arw/holes.tex))
- [intrinsic](supplementary/seeded-arw/intrinsic.pdf). Assuming a fixed high moment bound $\E_r |B_0|^p \leq A$ ($p \geq 7$) on the $2$-edge-connected component of the origin in high-dimensional seeded activated random walk on an odd torus with independent killing per jump, we establish uniform asymptotics for the expected number of visited sites at each bridge depth~$h$ and prove moment bounds $\E_r R_h^j \leq C(1 + h)^{2j - 1}$ ($1 \leq j \leq p$) for intrinsic bridge-depth balls. (**self-contained** · [TeX](supplementary/seeded-arw/intrinsic.tex))
- [fuel](supplementary/seeded-arw/fuel.pdf). For high-dimensional seeded activated random walk on a discrete torus with independent local departure caps exceeding a fixed power $K = \lceil D^B \rceil$ of the degree~$D = 2d$ by a geometric random tail of mean $K^{\nf{1}{2}}$, we establish exponential upper-tail bounds on weighted sums of visits and departures at densities up to $\rhostar + D^{-A}$, achieving arbitrarily small prescribed inverse-degree density~$D^{-b}$ for every fixed~$B \geq 8$ and~$b > 0$. (**self-contained** · [TeX](supplementary/seeded-arw/fuel.tex))
- [earlycap](supplementary/seeded-arw/earlycap.pdf). For high-dimensional seeded activated random walk on~$\Z^d$ at and slightly above the true single-seed survival threshold~$\rhostar$, we establish exponential upper tails on the scale~$L^4$ for the total number of jumps inside every Euclidean ball of radius $L \leq D^k$, where $D = 2d$ and $k > 0$ is arbitrary and fixed. (**self-contained** · [TeX](supplementary/seeded-arw/earlycap.tex))
- [dilute](supplementary/seeded-arw/dilute.pdf). For high-dimensional seeded activated random walk on a discrete torus with independent killing per jump, we bound the sum of the occupation field smoothed by a fixed even number of random walk steps over every large connected set near the origin by an arbitrarily small inverse power of the degree~$D = 2d$ times the size of the set. (**self-contained** · [TeX](supplementary/seeded-arw/dilute.tex))
- [bridges](supplementary/seeded-arw/bridges.pdf). We establish two sufficient uniform bounds on finite-volume avalanches of seeded activated random walk in high dimensions that together imply the mean-field survival, critical range, and critical jump-count exponents at fixed sufficiently large dimension. (**self-contained** · [TeX](supplementary/seeded-arw/bridges.tex))
- [density](supplementary/seeded-arw/density.pdf). For high-dimensional activated random walk in a finite cube that is fully visited, we establish an exponential lower-tail bound on the terminal particle count, uniform over all deterministic active inputs, at a density strictly exceeding the single-seed survival threshold~$\rhostar$. (**self-contained** · [TeX](supplementary/seeded-arw/density.tex))
- [cycles](supplementary/seeded-arw/cycles.pdf). For high-dimensional seeded activated random walk on an odd torus of side~$N$ with independent killing probability $1 / N$ per jump, delete all bridges from the undirected multigraph of surviving jumps and let $E_0$ count the edges (with multiplicities) in the $2$-edge-connected component $B_0$ containing the origin. (**self-contained** · [TeX](supplementary/seeded-arw/cycles.tex))
- [chains](supplementary/seeded-arw/chains.pdf). For high-dimensional seeded activated random walk on an odd torus with independent killing per jump, we prove two exponential structural estimates on the multigraph of surviving jumps. (**self-contained** · [TeX](supplementary/seeded-arw/chains.tex))
- [articulation](supplementary/seeded-arw/articulation.pdf). In the undirected jump multigraph of a high-dimensional seeded activated random walk on an odd torus with independent killing per jump, delete all bridges and decompose the resulting $2$-edge-connected component of the origin into its biconnected components. (**self-contained** · [TeX](supplementary/seeded-arw/articulation.tex))
- [packing](supplementary/seeded-arw/packing.pdf). For seeded activated random walk on high-dimensional odd tori with uniform nearest-neighbor jumps, fixed sleep rate, and inverse-side killing, we study deterministic ordered families of disjoint subsets whose size-biased avalanches have small probability of visiting earlier groups. (**self-contained** · [TeX](supplementary/seeded-arw/packing.tex))
- [spatial](supplementary/seeded-arw/spatial.pdf). For nearest-neighbor activated random walk on $\Z^d$ with fixed sleep rate $\lambda>0$ among independent $\mathrm{Bernoulli}(r)$ sleeping particles and a deterministic finite collection $\alpha$ of extra active particles, we extend the Green-function bound on expected site departures down to any prescribed inverse-polynomial deficit $C_q(2d)^{-q}$ below the single-seed threshold $\rho_*$ in sufficiently high dimension. (**self-contained** · [TeX](supplementary/seeded-arw/spatial.tex))
- [tilt](supplementary/seeded-arw/tilt.pdf). For nearest-neighbor activated random walk on $\Z^d$ with fixed sleep rate $\lambda>0$ among independent $\mathrm{Bernoulli}(r)$ sleeping particles, we extend the all-fixed-order near-critical susceptibility inequality to measures tilted by arbitrary bounded nonnegative increasing functions $F$ of visits and departures, controlling the tilt cost via Pinsker's inequality, relative entropy, and mean range. (**self-contained** · [TeX](supplementary/seeded-arw/tilt.tex))
- [terminal](supplementary/seeded-arw/terminal.pdf). For seeded activated random walk on a finite transient network weighted by an arbitrary bounded nonnegative increasing functional $F$ of visits and departures, we express the tilted expected excess occupation through independent return tests started directly from the realized terminal sleeper field. (**self-contained** · [TeX](supplementary/seeded-arw/terminal.tex))
- [routing](supplementary/seeded-arw/routing.pdf). On an arbitrary finite killed network with site-dependent sleep probabilities and deterministic initial stable bits, we compare two nested activated random walk histories ordered by directed edge counts and visited sites. (**self-contained** · [TeX](supplementary/seeded-arw/routing.tex))
- [releases](supplementary/seeded-arw/releases.pdf). For seeded activated random walk on $\Z^d$ with fixed sleep rate $\lambda>0$, we analyze the single-seed threshold $\rho_*$ through a truncated-release expansion using multiple weak sites. (**self-contained** · [TeX](supplementary/seeded-arw/releases.tex))
- [returns](supplementary/seeded-arw/returns.pdf). For seeded activated random walk on $\Z^d$ with fixed sleep rate $\lambda>0$, we start with one active particle at the origin and independent $\mathrm{Bernoulli}(\rho)$ sleeping particles elsewhere. (**self-contained** · [TeX](supplementary/seeded-arw/returns.tex))
- [overlap](supplementary/seeded-arw/overlap.pdf). For nearest-neighbor activated random walk on $\Z^d$ with sleep rate $\lambda>0$, we consider independent $\mathrm{Bernoulli}(r)$ sleeping particles together with an arbitrary deterministic finite collection of additional active particles. (**self-contained** · [TeX](supplementary/seeded-arw/overlap.tex))
- [neighbors](supplementary/seeded-arw/neighbors.pdf). For seeded activated random walk on $\Z^d$ with sleep rate $\lambda>0$, we start with one active particle at the origin and independent $\mathrm{Bernoulli}(\rho)$ sleeping particles elsewhere. (**self-contained** · [TeX](supplementary/seeded-arw/neighbors.tex))
- [Two local inputs by reversal of an occupied walk](supplementary/seeded-arw/reversal.pdf). An extra particle in a test with two active inputs at one site can be routed up to a first vacancy. ([TeX](supplementary/seeded-arw/reversal.tex) · [check](supplementary/seeded-arw/reversal-check.md))

### Long-range models (1)

- [converse](supplementary/long-range/converse.pdf). In activated random walk on finite boxes of $\Z^d$ with wired boundary conditions, active particles perform simple symmetric random walks and fall asleep at a positive rate, while sleeping particles awaken on contact with active ones. (**self-contained** · [TeX](supplementary/long-range/converse.tex))

### The stochastic sandpile (6)

- [influence](supplementary/stochastic-sandpile/influence.pdf). For the nearest-neighbor stochastic sandpile with paired independent jumps and subcritical Poisson initial particle counts on the integer lattice, we study the total jump response triggered by adding a single particle at the origin. (**self-contained** · [TeX](supplementary/stochastic-sandpile/influence.tex))
- [pressure](supplementary/stochastic-sandpile/pressure.pdf). For the nearest-neighbor paired stochastic sandpile with Poisson initial density below one half on any finite lattice domain, we prove that in all sufficiently high dimensions the regions where the mean incoming jump count exceeds the mean-field fixed point remain small and highly compressible. (**self-contained** · [TeX](supplementary/stochastic-sandpile/pressure.tex))
- [criterion](supplementary/stochastic-sandpile/criterion.pdf). For the nearest-neighbor stochastic sandpile with paired independent jumps and subcritical Poisson initial particle counts on the integer lattice, we establish a finite-box criterion for exponential localization of the odometer and its central limit theorem. (**self-contained** · [TeX](supplementary/stochastic-sandpile/criterion.tex))
- [prescribed](supplementary/stochastic-sandpile/prescribed.pdf). In the high-dimensional paired stochastic sandpile with subcritical Poisson initial particle counts below one half, we study stabilization on an arbitrary finite set driven additionally by independent exterior reservoir emissions under a boundary-reflected kernel. (**self-contained** · [TeX](supplementary/stochastic-sandpile/prescribed.tex))
- [curvature](supplementary/stochastic-sandpile/curvature.pdf). For the nearest-neighbor stochastic sandpile with paired independent jumps and subcritical homogeneous Poisson initial counts on the integer lattice, we analyze the gradient and Hessian of the expected odometer at the origin with respect to site input intensities. (**self-contained** · [TeX](supplementary/stochastic-sandpile/curvature.tex))
- [components](supplementary/stochastic-sandpile/components.pdf). For the nearest-neighbor stochastic sandpile on the integer lattice with independent Poisson initial counts, we prove a subcritical odometer central limit theorem throughout a positive density interval independent of the dimension. (**self-contained** · [TeX](supplementary/stochastic-sandpile/components.tex))

### The stationary state, number fluctuations and the critical wired chain (43)

- [after](supplementary/stationary-state/after.pdf). In activated random walk on finite boxes of $\Z^d$ with wired boundary conditions, active particles perform simple random walks and fall asleep at a positive rate, while sleeping particles awaken upon contact with active ones. (**self-contained** · [TeX](supplementary/stationary-state/after.tex))
- [conditional](supplementary/stationary-state/conditional.pdf). In activated random walk on finite boxes of $\Z^d$ with wired boundary conditions, active particles perform simple symmetric random walks and fall asleep at a positive rate, while sleeping particles awaken on contact with active ones. (**self-contained** · [TeX](supplementary/stationary-state/conditional.tex))
- [branches](supplementary/stationary-state/branches.pdf). In activated random walk on finite boxes of $\Z^d$ with wired boundary conditions, active particles perform simple symmetric random walks and fall asleep at a positive rate, while sleeping particles awaken on contact with active ones. (**self-contained** · [TeX](supplementary/stationary-state/branches.tex))
- [trace](supplementary/stationary-state/trace.pdf). In activated random walk on an arbitrary finite transient killed network with wired boundary conditions, we prove that increasing the internal transition probabilities entrywise (at the expense of killing) increases the stationary mean number of sleeping particles by at most the jump-probability-weighted increase in the trace of the Green matrix. (**self-contained** · [TeX](supplementary/stationary-state/trace.tex))
- [white](supplementary/stationary-state/white.pdf). We study the continuous random response fields that arise as scaling limits of the driven-dissipative wired Markov chain of activated random walk in dimensions two and three if every subvolume power bound on the infinite-volume cube-count variance fails. (**self-contained** · [TeX](supplementary/stationary-state/white.tex))
- [tree](supplementary/stationary-state/tree.pdf). We construct a measure-preserving change of coordinates on two-sided instruction stacks between the stationary distribution of the driven-dissipative wired Markov chain of activated random walk and an ordinary killed random walk environment on an arbitrary finite transient network with positive finite sleep rates. (**self-contained** · [TeX](supplementary/stationary-state/tree.tex))
- [scale](supplementary/stationary-state/scale.pdf). In one-dimensional activated random walk on finite integer domains with fixed sleep rate $\lambda\in(0,\infty)$ and wired boundary conditions, active particles perform simple symmetric random walks and attempt to fall asleep at rate $\lambda$, while sleeping particles awaken on contact. (**self-contained** · [TeX](supplementary/stationary-state/scale.tex))
- [tags](supplementary/stationary-state/tags.pdf). We study the stationary distribution $\pi$ of the driven-dissipative wired Markov chain of activated random walk on an arbitrary finite transient network with positive finite sleep rates by tracking individual tagged particles through a queue with separated jump-destination draws, lone-particle sleep tests, and deterministic waking collisions. (**self-contained** · [TeX](supplementary/stationary-state/tags.tex))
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
- [ceilings](supplementary/stationary-state/ceilings.pdf). In activated random walk on a finite killed network, the stationary distribution under wired boundary conditions can be sampled from two-sided instruction stacks conditioned on the event that the index-zero jump directions contain no directed cycle. (**self-contained** · [TeX](supplementary/stationary-state/ceilings.tex))
- [boundary](supplementary/stationary-state/boundary.pdf). In one-dimensional activated random walk on a finite integer interval with wired boundary conditions, active particles perform simple symmetric random walks and fall asleep at a positive rate, while sleeping particles awaken upon contact with active ones. (**self-contained** · [TeX](supplementary/stationary-state/boundary.tex))
- [blocks](supplementary/stationary-state/blocks.pdf). In one-dimensional activated random walk on a finite interval with wired boundary conditions, active particles perform simple symmetric random walks and fall asleep at a positive rate, while sleeping particles awaken on contact with active ones. (**self-contained** · [TeX](supplementary/stationary-state/blocks.tex))
- [A potential ordering for nonlinear tests of future response lists](supplementary/stationary-state/nonlinear.pdf). ([TeX](supplementary/stationary-state/nonlinear.tex) · [check](supplementary/stationary-state/nonlinear-check.md))
- [Localizing the potential of wired activated random walk](supplementary/stationary-state/local.pdf). Suppose the supremum of the centered potential in every finite box of size $N$ has exponential norm at most $C N^\zeta$, with $0<\zeta<2$. ([TeX](supplementary/stationary-state/local.tex) · [check](supplementary/stationary-state/local-check.md))
- [Stationary additions, walk paths and odometer variances](supplementary/stationary-state/odometer.pdf). ([TeX](supplementary/stationary-state/odometer.tex) · [check](supplementary/stationary-state/odometer-check.md))

### Other results (1)

- [omission](supplementary/other/omission.pdf). We study activated random walk on an arbitrary finite transient network with positive finite sleep rates and killing at a sink, allowing self-loops. (**self-contained** · [TeX](supplementary/other/omission.tex))
