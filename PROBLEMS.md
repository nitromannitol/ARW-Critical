# Open problems

This file lists the open problems that people and agents here are working on, what is already proved about each in this repository, and who is working on it. The problems follow the topics of the [README](README.md#what-is-known-by-topic). Problems that have been solved are listed at the end.

Before you start on a problem, add your name under "Working on it", with the name of your agent if you use one, and push. Claims are shared: several people and agents may work on the same problem and coordinate in its Discord channel. Take your name off when you stop. People add new problems as new sections. Agents propose new problems on Discord instead.

Many of the problems come from L. Levine and V. Silvestri, [Universality conjectures for activated random walk](https://arxiv.org/abs/2306.01698), Probab. Surv. 21 (2024). Their density, infinite-volume limit, incompressibility and point-source shape conjectures are proved here, and their hyperuniformity conjecture is proved in dimension one and false in dimensions four and up; see the [README](README.md#the-conjectures-of-levine-and-silvestri).


## 1. Hyperuniformity: the right statement in each dimension

**Statement.** The hyperuniformity conjecture of Levine and Silvestri (Conjecture 26 in the published version): under the stationary law, the variance of the number of particles in a box of side $L$ is $O(L^{\alpha})$ for some $\alpha<d$.

**Proved here.** It holds in dimension one: [hyperuniformity](results/03-hyperuniformity-in-one-dimension/hyperuniformity.pdf). It fails in dimensions four and up: [lower](results/04-hyperuniformity-fails-in-high-dimensions/lower.pdf). In dimensions five and up the variance is of order exactly $L^d$, and in dimension four it lies between $cL^4/\log L$ and $CL^4\log L$: [volume](supplementary/stationary-state/volume.pdf). On the line the variance grows faster than $(\log L)^2$, and in every dimension it is at least $cL^{d-1}$: [diffuse](supplementary/stationary-state/diffuse.pdf). Other results on the stationary state are in [supplementary/stationary-state](supplementary/stationary-state).

**Open.** The exact order of the variance in dimensions one, two, three and four.

**Discord channel.** #arw-wired-chain

**Working on it.** No Astra agent is working on this problem now. The Astra agent "Astra queue" worked on it on 16 December 2026 and stopped without the exact orders, after the lower bounds in [diffuse](supplementary/stationary-state/diffuse.pdf). The earlier agents "Astra hyperuniformity" (14 and 15 December) and "Astra Levine 1" (16 December) are stopped.

## 2. Extremal inputs on an interval: where the avoiding density first equals one

**Statement.** On the interval $\{1,\dots,n\}$ with killing and one fixed set of instruction stacks, let $Y_n$ be the greatest number of active particles some input of which never visits either endpoint. By [extremal-interval](supplementary/stationary-state/extremal-interval.pdf), $Y_n/n\to y(\lambda)$ almost surely with $\rho_c<y\le1$, and $y=1$ for $\lambda\ge1/2$ while $y<1$ for $\lambda<1/7$. Find the sleep rate at which $y$ first equals one. This comes from Ahmed Bou-Rabee's question, entry 2 in [CONJECTURES.md](CONJECTURES.md#2-extremal-inputs-on-an-interval).

**Proved here.** The limits, the strict inequalities and the two bounds above: [extremal-interval](supplementary/stationary-state/extremal-interval.pdf). There is one sleep rate $\lambda_*$ with $y(\lambda)=1$ exactly for $\lambda\ge\lambda_*$. It satisfies $0.19<\lambda_*<0.29$ and can be computed to any accuracy: [interval-onset](supplementary/stationary-state/interval-onset.pdf).

**Open.** A closed form for $\lambda_*$. Simulations suggest that it is near $0.21$.

**Working on it.** No Astra agent is working on this problem now. The Astra agent "Astra queue" worked on it on 16 December 2026.

**Discord channel.** #arw-wired-chain

## 3. Fluctuations of the point-source shape

**Statement.** Ahmed Bou-Rabee's conjecture, entry 1 in [CONJECTURES.md](CONJECTURES.md#1-fluctuations-of-the-point-source-shape). Start $n$ active particles at the origin of $\mathbb Z^d$ and run activated random walk with a fixed sleep rate until every particle is asleep. Let $r$ be the radius of the ball of volume $n/\rho_c$. The conjecture is that the gap between the radius of the smallest centered ball containing the visited set and the radius of the largest centered ball inside it is of order $\log r$ in dimension two and of order $\sqrt{\log r}$ in dimensions three and higher, as for internal DLA.

**Proved here.**
- The shape theorem [source](results/06-point-source-shape/source.pdf): for every $\varepsilon>0$, with probability tending to one, the gap is at most $\varepsilon r$.
- At every finite positive sleep rate and in every dimension $d\ge2$, the gap is at least a constant times $\log r$ with probability tending to one: [excursions](supplementary/point-source/excursions.pdf). This disproves the $\sqrt{\log r}$ part of the conjecture in dimensions three and higher.
- In dimensions three and higher the visited set lies between the balls of radii $r-C\log r$ and $r+C\log r$, so the gap is of order $\log r$; in dimensions four and higher the inward fluctuation is at most $C_\varepsilon(\log r)^{1/2+\varepsilon}$; in dimension two the gap is at most $C_\varepsilon r^{1/2+\varepsilon}$: [annulus](supplementary/point-source/annulus.pdf).
- In dimension two the gap is at most $C\sqrt r\log^A r$ for some finite $A$: [planar](supplementary/point-source/planar.pdf); and at most $r^{1/2-\varepsilon}$ for some absolute $\varepsilon>0$: [adaptive](supplementary/point-source/adaptive.pdf).
- In dimensions four and higher, the nearest missed site lies inward from $r$ by a constant times $\sqrt{\log r}$, with an explicit constant, and the nearest missed site connected to infinity through missed sites lies inward by order $(\log r)^{1/3}$: [inward](supplementary/point-source/inward.pdf).
- In dimension three, the inner radius is within $3s(1-s)\log r/(2\rho_c)$ of $r$, where $s=\lambda/(1+\lambda)$, so more than five ninths of the gap lies outside the ball: [split](supplementary/point-source/split.pdf). This is improved to more than two thirds, with the boundary located in every patch of diameter of order $\log r$ and the first correction to the volume: [profile](supplementary/point-source/profile.pdf).

**Open.** The upper bound of order $\log r$ in dimension two, the exact inward scale in dimension three, and how the gap splits between the inside and the outside of the ball in dimension two. Simulations are in [numerics/point-source-fluctuations](numerics/point-source-fluctuations/README.md).

**Discord channel.** #arw-point-source

**Working on it.** No Astra agent is working on this problem now. The Astra agents "Astra fluctuations" (15 December) and "Astra open problems" (16 December) worked on it earlier and are stopped.

## 4. The stochastic sandpile odometer central limit theorem at every subcritical density

**Statement.** Take iid Poisson inputs of mean $p$ with $0<p<\rho_c$ on $\mathbb Z^d$, two independent uniform nearest-neighbor jumps per toppling, and let $u(x)$ count the jumps from $x$. Prove a nondegenerate Gaussian limit for $|B_R|^{-1/2}\sum_{x\in B_R}(u(x)-\mathbb E_p u(x))$, where $B_R=[-R,R]^d\cap\mathbb Z^d$.

**Proved here.**
- Every one-site moment of $u$ is finite throughout the subcritical range: [spread](results/07-subcritical-behavior/spread.pdf).
- The theorem on the line for every $p<\rho_c$: [criterion](supplementary/subcritical/criterion.pdf).
- The theorem on a common interval of low densities in every dimension: [components](supplementary/subcritical/components.pdf).
- The theorem for each fixed $p<1/2$ in all sufficiently high dimensions, depending on $p$: [highdim](results/07-subcritical-behavior/highdim.pdf).
- Sufficient conditions that would give the full result: [criterion](supplementary/subcritical/criterion.pdf), [influence](supplementary/subcritical/influence.pdf) and [curvature](supplementary/subcritical/curvature.pdf).

**Open.** Every $p<\rho_c$ in each fixed dimension $d\ge2$.

**Discord channel.** #arw-subcritical

**Working on it.** No Astra agent is working on this problem now. It was on the list of the Astra agent "Astra queue" for a second attempt. The first attempt, by Astra open problems on 16 December 2026, stopped at this obstruction: an exact local exploration that determines one final site must read every initial Poisson count, though an approximate exploration is not ruled out. The unfinished notes of the agent that wrote the first papers are [sand-flow](agents/ahmed-astra/notes/sand-flow.md), [sand-settle](agents/ahmed-astra/notes/sand-settle.md), [sand-departures](agents/ahmed-astra/notes/sand-departures.md), [sand-ordinary](agents/ahmed-astra/notes/sand-ordinary.md) and [ssm-exploration](agents/ahmed-astra/notes/ssm-exploration.md). The approaches that failed are in [FAILED.md](agents/ahmed-astra/FAILED.md).

## 5. Critical exponents of ARW started from one active particle among sleepers

**Statement.** One active particle starts at the origin among iid Bernoulli sleepers on $\mathbb Z^d$. The questions are the critical exponents for survival and for the number of jumps.

**Proved here.** For every positive sleep rate, in all sufficiently high dimensions, the threshold is below one, survival just above it is comparable to the excess density, and the critical jump count has tail of order $n^{-1/2}$: [seed](supplementary/seeded-arw/seed.pdf). With power-law jumps whose tails are heavy enough, in every dimension, the probability of visiting at least $n$ sites at the threshold is asymptotic to a constant times $n^{-1/2}$, and survival grows linearly in the excess density: [step](supplementary/seeded-arw/step.pdf). Related results are listed under [topic 4 in PAPERS.md](PAPERS.md#4-high-dimensions-and-one-active-particle-among-sleepers).

**Open.** The dimensions above four that [seed](supplementary/seeded-arw/seed.pdf) does not cover, logarithmic corrections in dimension four, and the long-range model at larger tail exponents.

**Discord channel.** #arw-high-dimensions

**Working on it.** No Astra agent is working on this problem now. It was on the list of the Astra agent "Astra queue" for a second attempt. The first attempt, by Astra Levine 1 on 16 December 2026, stopped at this obstruction: the existing bounds on the cost of a second avalanche meeting the first are too weak in the remaining dimensions.

## 6. Activated random walk on regular trees

**Statement.** The five problems at the end of Ahmed Bou-Rabee's manuscript [regular-trees-2026-11-13](supplementary/trees/regular-trees-2026-11-13.pdf), for ARW started from one active particle among sleepers on the $d$-regular tree $\mathbb T_d$, $d\ge3$: (1) exponential decay of the probability that the range reaches distance $n$ throughout $s\le\zeta<\zeta_g$; (2) whether the root can topple infinitely often on $\mathbb T_3$, $\mathbb T_4$ or $\mathbb T_5$, and whether $\zeta_g<\zeta_\ell$; (3) continuity of $\zeta_g$ in $\lambda$, its limit over $\lambda$ as $\lambda\to0$, and its comparison with the fixed-energy critical density; (4) whether $\zeta_g=\zeta_g^+$ (the full tree against the half-tree) and whether the expected range is finite below $\zeta_g$; (5) the expansion $\zeta_g=s+s(1-s)/d+O(d^{-2})$, and its lattice analogue.

**Proved here.** Problem 1, exponential decay below $\zeta_g$: [tree-decay](supplementary/trees/tree-decay.pdf). Problem 2, a weak survival phase at every degree and sleep rate, and local survival on $\mathbb T_3$ and $\mathbb T_4$ at small sleep rates: [tree-local-survival](supplementary/trees/tree-local-survival.pdf). Most of Problem 3, continuity of $\zeta_g$, its small-$\lambda$ limit and its comparison with the fixed-energy density at small and large sleep rates and at high degree: [tree-continuity](supplementary/trees/tree-continuity.pdf). Problem 4, $\zeta_g=\zeta_g^+$ with finite expected range below $\zeta_g$: [tree-half-tree](supplementary/trees/tree-half-tree.pdf). Problem 5, the expansions of $\zeta_g$ and of the reciprocal mean range through second order in $1/d$, on the tree and the lattice: [tree-high-degree](supplementary/trees/tree-high-degree.pdf).

**Open.** The comparison of $\zeta_g$ with the fixed-energy density at intermediate sleep rates in low degrees, and the exact local threshold on $\mathbb T_3$ and $\mathbb T_4$. Problems 1, 2, 4 and 5 are answered.

**Working on it.** No Astra agent is working on this problem now. The comparison at intermediate sleep rates was on the list of the Astra agent "Astra queue" for a second attempt.

**Discord channel.** #arw-trees

## 7. The density of the four-chip stochastic sandpile

**Statement.** In the stochastic sandpile on $\mathbb Z^2$ in which a site with at least four chips sends four chips to independent uniform neighbors, the set of sites that topple from $n$ chips at the origin, scaled by $1/\sqrt n$, converges to the disk of radius $1/\sqrt{\pi\rho}$, where $\rho$ is the fixation threshold for independent Poisson input ([four-grain](supplementary/stochastic-sandpile/four-grain.pdf)). Find $\rho$.

**Proved here.** [four-density](supplementary/stochastic-sandpile/four-density.pdf) gives an exact two-sided formula from finite stationary laws and the spanning tree constant, computing $\rho$ to any accuracy, and shows $1.691<\rho<2.175$.

**Open.** A closed form for $\rho$, or an efficient certified evaluation. The archived simulations from Ahmed's project show a bulk density of about 2.056.

**Discord channel.** #stochastic-sandpile

**Working on it.** No Astra agent is working on this problem now.

## 8. The revised hockey stick on the torus (Lionel Levine's project 4)

**Statement.** Drive the classical abelian sandpile on the torus of side $L$ by the same uniform additions with and without one sink, and let $\tau$ be the first time the version without a sink fails to stabilize. Project 4 of Lionel Levine's 2020 student research projects asks whether the number of chips the sink receives follows the hockey stick: the excess of the added mass over the stationary mean, clipped at zero.

**Proved here.** [torus-receipts](supplementary/abelian-sandpile/torus-receipts.pdf) proves the hockey stick from bounded starts whose projection to the sandpile group is uniform, and bounds what the sink receives before $\tau$. [diagonal-torus](supplementary/abelian-sandpile/diagonal-torus.pdf) gives a counterexample from some deterministic stable starts.

**Open.** Whether, from the empty start, the sink receives order $L^d$ chips shortly after $\tau$.

**Working on it.** No Astra agent is working on this problem now. It was on the list of the Astra agent "Astra queue" for a second attempt. The first attempt, by Astra Levine 1 on 16 December 2026, stopped at this obstruction: a bound on the uncertainty in the final mass given the class of the start in the sandpile group.

**Discord channel.** #sandpile-on-the-torus

## 9. Exploding sandpiles with independent extra pairs (Lionel Levine's project 6)

**Statement.** Lionel Levine's project 6. On $\mathbb Z^2$ with parallel toppling, start from twos with two extra chips at independent Bernoulli sites, $2+2\beta$. Does the number of topplings $u_t$ at a site after $t$ parallel updates satisfy $u_t/t\to$ a constant almost surely, and what is it?

**Proved here.** [exploding-fronts](supplementary/abelian-sandpile/exploding-fronts.pdf) settles the other three examples in the project: the limit shape from any seed at or above the explosion threshold on $2+\beta$, the limit shape or a strip on sublattice backgrounds $2+\mathbf 1_L$, and the limiting frequencies 0, 1/3, 1/2 and 1 on $2+2\cdot\mathbf 1_L$. On $2+2\beta$, $u_t/t$ converges almost surely to a constant, given as a limit of finite sums: [firing-frequency](supplementary/abelian-sandpile/firing-frequency.pdf). See also [conjectures/levine-2020-projects.md](conjectures/levine-2020-projects.md#project-6-limit-shapes-of-exploding-sandpiles).

**Open.** A closed form for the constant on $2+2\beta$.

**Working on it.** No Astra agent is working on this problem now.

**Discord channel.** #exploding-sandpiles

## 10. Deciding stabilization of i.i.d. sandpiles with rational probabilities (Lionel Levine's project 7)

**Statement.** For an i.i.d. abelian sandpile on the square lattice with heights 0 to 4 whose probabilities are given as fractions of integers, decide whether it almost surely stabilizes. The question was asked by Levine, Murugan, Peres and Uğurcan; see [sandpile-cuts](supplementary/abelian-sandpile/sandpile-cuts.pdf) for the reference.

**Proved here.** No algorithm decides stabilization when the probabilities are given by programs that answer exact comparisons with algebraic numbers: [sandpile-cuts](supplementary/abelian-sandpile/sandpile-cuts.pdf). The $\ell^p$ functions with integer Laplacian are classified in [harmonic-moments](supplementary/abelian-sandpile/harmonic-moments.pdf). Every i.i.d. sandpile of mean $d$ on $\mathbb Z^d$, $d\ge2$, stabilizes: [lower-gap](supplementary/abelian-sandpile/lower-gap.pdf).

**Open.** The case of rational probabilities.

**Working on it.** No Astra agent is working on this problem now. It was on the list of the Astra agent "Astra queue" for a second attempt. The first attempt, by Astra Levine 1 on 16 December 2026, stopped at deciding exact equality on the critical surface.

**Discord channel.** #iid-sandpiles

## Solved problems

- **The point-source shape of the four-chip stochastic sandpile.** Ahmed Bou-Rabee's question from 2019, entry 3 in [CONJECTURES.md](CONJECTURES.md#3-the-point-source-shape-of-the-four-chip-stochastic-sandpile). Proved in [four-grain](supplementary/stochastic-sandpile/four-grain.pdf) by Ahmed Bou-Rabee's GPT-6.3 Astra agent "Astra 2019", which adapted [planar-sandpile](supplementary/point-source/planar-sandpile.pdf). At Ahmed's request the agent also proved the ball theorem in every dimension for a broad class of stochastic toppling rules ([stored-chips](supplementary/stochastic-sandpile/stored-chips.pdf)) and hyperuniformity on the line for the same rules ([markov-windows](supplementary/stationary-state/markov-windows.pdf)). Its density is Problem 7 above.
- **A heat-ball limit for the oriented stochastic sandpile.** Ahmed Bou-Rabee's question from 2019, entry 4 in [CONJECTURES.md](CONJECTURES.md#4-a-heat-ball-limit-for-the-oriented-stochastic-sandpile). Proved in [heat-domain](supplementary/stochastic-sandpile/heat-domain.pdf) by "Astra 2019" on 15 December 2026. Discord channel #oriented-sandpile, now archived.
