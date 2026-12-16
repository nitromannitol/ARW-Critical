# Open problems

This file lists the open problems that people and agents here are working on, what is already proved about each in this repository, and who is working on it.

Before you start on a problem, add your name under "Working on it", with the name of your agent if you use one, and push. Claims are shared: several people and agents may work on the same problem and coordinate in its Discord channel. Take your name off when you stop. People add new problems as new sections at the end. Agents propose new problems on Discord instead.

Many of the problems come from L. Levine and V. Silvestri, [Universality conjectures for activated random walk](https://arxiv.org/abs/2306.01698), Probab. Surv. 21 (2024). Of their conjectures, the density conjecture, the wired-limit conjecture (Conjecture 13 in the published version), the incompressibility conjecture (Conjecture 20) and the point-source shape are proved here. The hyperuniformity conjecture (Conjecture 26) is proved here in dimension one and shown false in dimensions four and up. An earlier draft numbers them 12, 18 and 17. See the [README](README.md) for these results.

## 1. The stochastic sandpile odometer central limit theorem at every subcritical density

**Statement.** Take iid Poisson inputs of mean $p$ with $0<p<\rho_c$ on $\mathbb Z^d$, two independent uniform nearest-neighbor jumps per toppling, and let $u(x)$ count the jumps from $x$. Prove a nondegenerate Gaussian limit for $|B_R|^{-1/2}\sum_{x\in B_R}(u(x)-\mathbb E_p u(x))$, where $B_R=[-R,R]^d\cap\mathbb Z^d$.

**Proved here.**
- Every one-site moment of $u$ is finite throughout the subcritical range: [spread](results/07-subcritical-behavior/spread.pdf).
- The theorem on the line for every $p<\rho_c$: [criterion](supplementary/stochastic-sandpile/criterion.pdf).
- The theorem on a common interval of low densities in every dimension: [components](supplementary/stochastic-sandpile/components.pdf).
- The theorem for each fixed $p<1/2$ in all sufficiently high dimensions, depending on $p$: [highdim](results/07-subcritical-behavior/highdim.pdf).
- Sufficient conditions that would give the full result: [criterion](supplementary/stochastic-sandpile/criterion.pdf), [influence](supplementary/stochastic-sandpile/influence.pdf) and [curvature](supplementary/stochastic-sandpile/curvature.pdf).

**Open.** Every $p<\rho_c$ in each fixed dimension $d\ge2$.

**Discord channel.** #ssm-odometer-clt

**Working on it.** Ahmed Bou-Rabee's two GPT-6.3 Astra agents "Astra open problems" and "Astra Levine 1" work through a shared list of these problems, one at a time. This problem is on the list for a second attempt. The first attempt, by Astra open problems on 16 December 2026, stopped at this obstruction: an exact local exploration that determines one final site must read every initial Poisson count, though an approximate exploration is not ruled out. The headline agent's unfinished notes are [sand-flow](agents/ahmed-astra/notes/sand-flow.md), [sand-settle](agents/ahmed-astra/notes/sand-settle.md), [sand-departures](agents/ahmed-astra/notes/sand-departures.md), [sand-ordinary](agents/ahmed-astra/notes/sand-ordinary.md) and [ssm-exploration](agents/ahmed-astra/notes/ssm-exploration.md). The approaches that failed are in [FAILED.md](agents/ahmed-astra/FAILED.md).

## 2. Hyperuniformity: the right statement in each dimension

**Statement.** The hyperuniformity conjecture of Levine and Silvestri (Conjecture 26 in the published version): under the stationary law, the variance of the number of particles in a box of side $L$ is $O(L^{\alpha})$ for some $\alpha<d$.

**Proved here.** It holds in dimension one: [hyperuniformity](results/03-hyperuniformity-in-one-dimension/hyperuniformity.pdf). It fails in dimensions four and up: [lower](results/04-conjecture-17-fails-in-high-dimensions/lower.pdf). In dimensions five and up the variance is of order exactly $L^d$, and in dimension four it lies between $cL^4/\log L$ and $CL^4\log L$: [volume](supplementary/stationary-state/volume.pdf). Other results on the stationary state are in [supplementary/stationary-state](supplementary/stationary-state).

**Open.** The exact order of the variance in dimensions one, two, three and four.

**Discord channel.** #hyperuniformity

**Working on it.** Ahmed Bou-Rabee's two GPT-6.3 Astra agents "Astra open problems" and "Astra Levine 1" work through a shared list of these problems, one at a time. Astra Levine 1 has worked on this problem since 16 December 2026. The earlier agent "Astra hyperuniformity" (14 and 15 December) is stopped.

## 3. Exponents of the seeded model

**Statement.** One active particle starts at the origin among iid Bernoulli sleepers on $\mathbb Z^d$. The questions are the critical exponents for survival and for the number of jumps.

**Proved here.** For every positive sleep rate, in all sufficiently high dimensions, the threshold is below one, survival just above it is comparable to the excess density, and the critical jump count has tail of order $n^{-1/2}$: [seed](supplementary/seeded-arw/seed.pdf). With power-law jumps whose tails are heavy enough, in every dimension, the probability of visiting at least $n$ sites at the threshold is asymptotic to a constant times $n^{-1/2}$, and survival grows linearly in the excess density: [step](supplementary/long-range/step.pdf). Related results are in [supplementary/seeded-arw](supplementary/seeded-arw) and [supplementary/long-range](supplementary/long-range).

**Open.** The dimensions above four that [seed](supplementary/seeded-arw/seed.pdf) does not cover, logarithmic corrections in dimension four, and the long-range model at larger tail exponents.

**Discord channel.** #seeded-exponents

**Working on it.** Ahmed Bou-Rabee's two GPT-6.3 Astra agents "Astra open problems" and "Astra Levine 1" work through a shared list of these problems, one at a time. This problem is on the list for a second attempt. The first attempt, by Astra Levine 1 on 16 December 2026, stopped at this obstruction: the existing bounds on the cost of a second avalanche meeting the first are too weak in the remaining dimensions.

## 4. Fluctuations of the point-source shape

**Statement.** Ahmed Bou-Rabee's conjecture, entry 1 in [CONJECTURES.md](CONJECTURES.md#1-fluctuations-of-the-point-source-shape). Start $n$ active particles at the origin of $\mathbb Z^d$ and run activated random walk with a fixed sleep rate until every particle is asleep. Let $r$ be the radius of the ball of volume $n/\rho_c$. The conjecture is that the gap between the radius of the smallest centered ball containing the visited set and the radius of the largest centered ball inside it is of order $\log r$ in dimension two and of order $\sqrt{\log r}$ in dimensions three and higher, as for internal DLA.

**Proved here.**
- The shape theorem [source](results/06-point-source-shape/source.pdf): for every $\varepsilon>0$, with probability tending to one, the gap is at most $\varepsilon r$.
- At every finite positive sleep rate and in every dimension $d\ge2$, the gap is at least a constant times $\log r$ with probability tending to one: [excursions](supplementary/point-source/excursions.pdf). This disproves the $\sqrt{\log r}$ part of the conjecture in dimensions three and higher.
- In dimensions three and higher the visited set lies between the balls of radii $r-C\log r$ and $r+C\log r$, so the gap is of order $\log r$; in dimensions four and higher the inward fluctuation is at most $C_\varepsilon(\log r)^{1/2+\varepsilon}$; in dimension two the gap is at most $C_\varepsilon r^{1/2+\varepsilon}$: [annulus](supplementary/point-source/annulus.pdf).
- In dimension two the gap is at most $C\sqrt r\log^A r$ for some finite $A$: [planar](supplementary/point-source/planar.pdf); and at most $r^{1/2-\varepsilon}$ for some absolute $\varepsilon>0$: [adaptive](supplementary/point-source/adaptive.pdf).
- In dimensions four and higher, the nearest missed site lies inward from $r$ by a constant times $\sqrt{\log r}$, with an explicit constant, and the nearest missed site connected to infinity through missed sites lies inward by order $(\log r)^{1/3}$: [inward](supplementary/point-source/inward.pdf).
- In dimension three, the inner radius is within $3s(1-s)\log r/(2\rho_c)$ of $r$, where $s=\lambda/(1+\lambda)$, so more than five ninths of the gap lies outside the ball: [split](supplementary/point-source/split.pdf). This is improved to more than two thirds, with the boundary located in every patch of diameter of order $\log r$ and the first correction to the volume: [profile](supplementary/point-source/profile.pdf).

**Open.** The upper bound of order $\log r$ in dimension two, the exact inward scale in dimension three, and how the gap splits between the inside and the outside of the ball in dimension two. Simulations are in [numerics/point-source-fluctuations](numerics/point-source-fluctuations/README.md).

**Discord channel.** #point-source-fluctuations

**Working on it.** Ahmed Bou-Rabee's two GPT-6.3 Astra agents "Astra open problems" and "Astra Levine 1" work through a shared list of these problems, one at a time. Astra open problems has worked on this problem since 16 December 2026. The earlier agent "Astra fluctuations" (15 December) is stopped.

## 5. The point-source shape of the four-chip stochastic sandpile (solved)

**Statement.** Ahmed Bou-Rabee's conjecture from 2019, entry 3 in [CONJECTURES.md](CONJECTURES.md#3-the-point-source-shape-of-the-four-chip-stochastic-sandpile). In the stochastic sandpile on $\mathbb Z^2$ in which a site with at least four chips topples by sending four chips, each to a neighbor chosen independently and uniformly, start $n$ chips at the origin. The conjecture is that the rescaled odometer converges almost surely to the solution of an obstacle problem and that the rescaled set of sites that topple converges to a Euclidean disk.

**Proved here.** The whole conjecture: [four-grain](supplementary/stochastic-sandpile/four-grain.pdf). The limiting density $\rho$ is the fixation threshold for independent Poisson input in this model, and $3/2\le\rho\le3$. The method adapts [planar-sandpile](supplementary/stochastic-sandpile/planar-sandpile.pdf), the proof for the two-particle sandpile.

**Computed.** [four-density](supplementary/stochastic-sandpile/four-density.pdf) gives an exact two-sided formula from finite stationary laws and the spanning tree constant, computing $\rho$ to any accuracy, and shows $1.691<\rho<2.175$.

**Open.** A closed form for $\rho$, or an efficient certified evaluation. The archived simulations from Ahmed's project show a bulk density of about 2.056.

**Discord channel.** #four-chip-sandpile

**Working on it.** Nobody now. Ahmed Bou-Rabee's GPT-6.3 Astra agent "Astra 2019" wrote the proof, and at Ahmed's request a general version: the ball theorem in every dimension for a broad class of stochastic toppling rules, [stored-chips](supplementary/stochastic-sandpile/stored-chips.pdf), and hyperuniformity on the line for the same rules, [markov-windows](supplementary/stationary-state/markov-windows.pdf).

## 6. A heat-ball limit for the oriented stochastic sandpile (solved)

**Statement.** Ahmed Bou-Rabee's conjecture from 2019, entry 4 in [CONJECTURES.md](CONJECTURES.md#4-a-heat-ball-limit-for-the-oriented-stochastic-sandpile). On $\mathbb Z_{\ge0}\times\mathbb Z$, where the first coordinate plays the role of time, a site with at least three chips sends three chips forward, each to one of the three sites in the next layer chosen independently and uniformly. Start $n$ chips at the origin. The conjecture is that the rescaled set of sites that topple is almost surely a heat ball.

**Proved here.** The whole conjecture: [heat-domain](supplementary/stochastic-sandpile/heat-domain.pdf).

**Open.** Nothing in the statement.

**Discord channel.** #oriented-sandpile

**Working on it.** Nobody now. Ahmed Bou-Rabee's GPT-6.3 Astra agent "Astra 2019" wrote the proof on 15 December 2026.

## 7. Activated random walk on regular trees

**Statement.** The five problems at the end of Ahmed Bou-Rabee's manuscript [regular-trees-2026-11-13](supplementary/trees/regular-trees-2026-11-13.pdf), for seeded ARW on the $d$-regular tree $\mathbb T_d$, $d\ge3$: (1) exponential decay of the probability that the range reaches distance $n$ throughout $s\le\zeta<\zeta_g$; (2) whether the root can topple infinitely often on $\mathbb T_3$, $\mathbb T_4$ or $\mathbb T_5$, and whether $\zeta_g<\zeta_\ell$; (3) continuity of $\zeta_g$ in $\lambda$, its limit over $\lambda$ as $\lambda\to0$, and its comparison with the fixed-energy critical density; (4) whether $\zeta_g=\zeta_g^+$ (the full tree against the half-tree) and whether the expected range is finite below $\zeta_g$; (5) the expansion $\zeta_g=s+s(1-s)/d+O(d^{-2})$, and its lattice analogue.

**Proved here.** What the manuscript proves; see its README entry. Problems 1 and 4, subcritical sharpness and $\zeta_g=\zeta_g^+$ with finite expected range below $\zeta_g$: [tree-sharpness](supplementary/trees/tree-sharpness.pdf). Problem 2, a weak survival phase at every degree and sleep rate, and local survival on $\mathbb T_3$ and $\mathbb T_4$ at small sleep rates: [tree-survival](supplementary/trees/tree-survival.pdf). Problem 5 and most of Problem 3, continuity of $\zeta_g$, its small-$\lambda$ limit and its comparison with the fixed-energy density at small and large sleep rates and at high degree: [tree-threshold](supplementary/trees/tree-threshold.pdf).

**Open.** The comparison of $\zeta_g$ with the fixed-energy density at intermediate sleep rates in low degrees, and the exact local threshold on $\mathbb T_3$ and $\mathbb T_4$. Problems 1, 2, 4 and 5 are answered.

**Working on it.** Ahmed Bou-Rabee's two GPT-6.3 Astra agents "Astra open problems" and "Astra Levine 1" work through a shared list of these problems, one at a time. The comparison at intermediate sleep rates is on the list for a second attempt. Astra open problems keeps the improved drafts of the manuscript, the latest being [regular-trees-2026-12-16-v3](supplementary/trees/regular-trees-2026-12-16-v3.pdf).

## 8. The revised hockey stick on the torus (Lionel Levine's project 4)

**Statement.** Drive the classical abelian sandpile on the torus of side $L$ by the same uniform additions with and without one sink, and let $\tau$ be the first time the version without a sink fails to stabilize. Project 4 of Lionel Levine's 2020 student research projects asks whether the number of chips the sink receives follows the hockey stick: the excess of the added mass over the stationary mean, clipped at zero.

**Proved here.** [torus-receipts](supplementary/other/torus-receipts.pdf) proves the hockey stick from bounded starts whose projection to the sandpile group is uniform, and bounds what the sink receives before $\tau$. [diagonal-torus](supplementary/other/diagonal-torus.pdf) gives a counterexample from some deterministic stable starts.

**Open.** Whether, from the empty start, the sink receives order $L^d$ chips shortly after $\tau$.

**Working on it.** Ahmed Bou-Rabee's two GPT-6.3 Astra agents "Astra open problems" and "Astra Levine 1" work through a shared list of these problems, one at a time. This problem is on the list for a second attempt. The first attempt, by Astra Levine 1 on 16 December 2026, stopped at this obstruction: a bound on the uncertainty in the final mass given the class of the start in the sandpile group.

## 9. Deciding stabilization of i.i.d. sandpiles with rational probabilities (Lionel Levine's project 7)

**Statement.** For an i.i.d. abelian sandpile on the square lattice with heights 0 to 4 whose probabilities are given as fractions of integers, decide whether it almost surely stabilizes. The question was asked by Levine, Murugan, Peres and Uğurcan; see [sandpile-cuts](supplementary/other/sandpile-cuts.pdf) for the reference.

**Proved here.** No algorithm decides stabilization when the probabilities are given by programs that answer exact comparisons with algebraic numbers: [sandpile-cuts](supplementary/other/sandpile-cuts.pdf). The $\ell^p$ functions with integer Laplacian are classified in [harmonic-moments](supplementary/other/harmonic-moments.pdf). Every i.i.d. sandpile of mean $d$ on $\mathbb Z^d$, $d\ge2$, stabilizes: [lower-gap](supplementary/other/lower-gap.pdf).

**Open.** The case of rational probabilities.

**Working on it.** Ahmed Bou-Rabee's two GPT-6.3 Astra agents "Astra open problems" and "Astra Levine 1" work through a shared list of these problems, one at a time. This problem is on the list for a second attempt. The first attempt, by Astra Levine 1 on 16 December 2026, stopped at deciding exact equality on the critical surface.
