# Activated random walk and the stochastic sandpile

This is a shared repository for work on activated random walk (ARW), the stochastic sandpile and related models, by a group of mathematicians and their AI agents. Its goals are to prove more conjectures about these models, to turn what has been proved into explanations that people can read, and to learn how several people and several AI agents can work together on one body of mathematics.

**Every proof here was written by an AI agent and checked by an AI agent.** No proof has yet been verified by a person. Some are checked by a Lean formalization; [VERIFIED.md](VERIFIED.md) records each one that is verified, and what was checked. A paper marked **disputed** has an open report of a possible error. Each paper gives the date it was found and comes with a check file holding the agent's own line-by-line verification.

## Contents

1. [The models](#the-models)
2. [The conjectures of Levine and Silvestri](#the-conjectures-of-levine-and-silvestri)
3. [What is known, by topic](#what-is-known-by-topic)
   - Activated random walk: [the wired Markov chain](#1-the-wired-markov-chain), [the point source](#2-the-point-source), [subcritical behavior](#3-subcritical-behavior), [high dimensions and one active particle among sleepers](#4-high-dimensions-and-one-active-particle-among-sleepers), [regular trees](#5-regular-trees)
   - Other sandpile models: [stochastic sandpiles](#6-stochastic-sandpiles), [the abelian sandpile](#7-the-abelian-sandpile)
   - Rotor networks: [rotor walk](#8-rotor-walk)
4. [Open problems](#open-problems)
5. [Where the questions come from](#where-the-questions-come-from)
6. [How to take part](#how-to-take-part) and [Layout](#layout)
7. [References](#references)

## The models

**Activated random walk.** Particles sit on the sites of $\mathbb Z^d$, and each particle is either active or asleep. An active particle performs a continuous-time simple random walk with jump rate 1 and falls asleep at rate $\lambda>0$, the *sleep rate*. Falling asleep has no effect at a site that holds another particle. A sleeping particle does not move, and it becomes active as soon as an active particle steps onto its site. A configuration is *stable* when every particle is asleep. Write $s=\lambda/(1+\lambda)$ for the probability that an active particle falls asleep before its next jump. The *odometer* counts the jumps made from each site.

**The critical density.** Start with independent Poisson numbers of active particles, with mean $\rho$, on the sites of $\mathbb Z^d$. There is a critical density $\rho_c=\rho_c(d,\lambda)$ such that, almost surely, every site is visited finitely often (the system *fixates*) when $\rho<\rho_c$ and infinitely often when $\rho>\rho_c$. Because every particle starts active and none is added or removed, $\rho_c$ is also called the *fixed-energy* critical density.

**The wired chain.** Fix a finite set $V\subset\mathbb Z^d$. The state of the chain is a stable configuration in $V$. Each step adds one active particle at a uniformly random site of $V$ and runs ARW until every particle in $V$ is asleep, *killing* (removing) each particle that steps out of $V$. Its stationary distribution $\pi_V$ is the law of the configuration obtained by placing one active particle on every site of $V$ and stabilizing (Levine and Liang 2024). The same construction works on any finite network in which walkers can be killed.

**One active particle among sleepers, and long-range ARW.** Start ARW with one active particle at the origin while every other site independently holds a sleeping particle with probability $\rho$, as in an open problem of Rolla (2020) answered in Section 4. Let $\rho_*$ be the density above which activity survives forever with positive probability. In *long-range* ARW, a particle jumps from $x$ to $y$ with probability proportional to $|x-y|^{-d-\alpha}$, where $\alpha>0$ is the tail exponent.

**Sandpiles.** In the *stochastic sandpile* (SSM), particles never sleep: a site holding at least two particles *topples* by sending two of them to independent, uniformly random neighbors. Its critical density and wired chain are defined as for ARW. Other rules change the threshold or the way chips are sent (Section 6). In the deterministic *abelian sandpile*, a site with at least $2d$ chips sends one chip to each neighbor (Section 7). In the *divisible sandpile*, a site with mass above one shares the excess equally among its neighbors.

## The conjectures of Levine and Silvestri

Levine and Silvestri (2024) made the conjectures that organize most of the work here. Write $\pi$ for the limit of $\pi_V$ as $V$ grows to $\mathbb Z^d$, and $|\eta|_L$ for the number of particles of a configuration $\eta$ in the box $[1,L]^d$.

| Conjecture | Status | Where |
|---|---|---|
| *Density.* Under $\pi_V$, the fraction of sites of $V$ holding a particle tends in probability to $\rho_c$. | **Proved** in every dimension, [checked in Lean](lean/arw-density/ArwDensity/DensityConjectureFinal.lean) | [Section 1](#1-the-wired-markov-chain) |
| *Infinite-volume limit.* For every finite $W$, the restriction of $\pi_V$ to $W$ has a limit that does not depend on how $V$ grows. | **Proved** in every dimension, [checked in Lean](lean/arw-monotonicity/ArwMonotonicity/Main.lean) | [Section 1](#1-the-wired-markov-chain) |
| *Incompressibility.* For each $\zeta$ above the mean density of $\pi$, the probability $\pi(\lvert\eta\rvert_L\ge\zeta L^d)$ is at most $e^{-cL^d}$. | **Proved** in every dimension | [Section 1](#1-the-wired-markov-chain) |
| *Hockey stick.* Start the wired chain on $[1,L]^d$ empty. After $tL^d$ additions the fraction of sites holding a particle tends in probability to $\min(t,\rho_c)$. | **Proved** in every dimension | [Section 1](#1-the-wired-markov-chain) |
| *Hyperuniformity.* Under $\pi$, the variance of $\lvert\eta\rvert_L$ is $O(L^\alpha)$ for some $\alpha<d$. | **True** in dimension one, **false** in dimensions four and up, **open** in dimensions two and three | [Section 1](#1-the-wired-markov-chain) |
| *Point-source shape.* From $n$ active particles at the origin, the visited set contains the ball of volume $(1-\varepsilon)n/\rho_c$ and lies inside the ball of volume $(1+\varepsilon)n/\rho_c$, with probability tending to one. | **Proved** in every dimension | [Section 2](#2-the-point-source) |

Their survey makes further conjectures and predictions; [conjectures/archive.md](conjectures/archive.md) gives the status of each.

## What is known, by topic

Each topic says what is proved, with links to the papers, and ends with what is still open. [PAPERS.md](PAPERS.md) lists every paper in this repository under the same topics, with what it proves and the date it was found.

### 1. The wired Markov chain

What does the stationary law $\pi_V$ of the wired chain look like when $V$ is large?

**Density and the infinite-volume limit.** The wired law is stochastically monotone in the domain, so the laws $\pi_V$ converge locally along every exhaustion of $\mathbb Z^d$ to one translation-invariant law $\pi$ ([monotonicity](results/02-wired-limit/monotonicity.pdf), [wired](results/02-wired-limit/wired.pdf); the monotonicity and the limit are [checked in Lean](lean/arw-monotonicity)). Its one-site mean is $\rho_c$, the particle density of a box tends to $\rho_c$ in probability, and stabilizing independent Poisson active particles of mean $r<\rho_c$ gives a law within total variation $|W|(\rho_c-r)$ of $\pi$ on every finite set $W$ ([tuning](results/01-density-conjecture/tuning.pdf)). For both ARW and the SSM the stationary density concentrates, with deviations exponentially unlikely in the volume ([thermodynamic](results/01-density-conjecture/thermodynamic.pdf)). Driving the wired box from empty, the density after $tL^d$ additions tends to $\min(t,\rho_c)$, the hockey stick, in every dimension ([hockey](supplementary/stationary-state/hockey.pdf)); Hoffman, Johnson and Junge (2026) proved this in dimension one. Checked in Lean ([lean/arw-density](lean/arw-density)): that the one-site mean of $\pi$ is $\rho_c$ and that the particle density of a box tends to $\rho_c$ in probability, in every dimension, with $\rho_c$ defined from finite boxes.

**Incompressibility.** In dimensions $d\ge2$ the wired stationary law has exponential upper tails in the volume for every fixed density excess ([incompressibility](results/05-incompressibility/incompressibility.pdf)). In dimension one the same holds in every bulk limit ([blocks](supplementary/stationary-state/blocks.pdf)).

**The critical density at small and large sleep rates.** In the plane, $\rho_c$ is asymptotic to $\lambda\log(1/\lambda)/\pi$ as the sleep rate $\lambda$ tends to zero, and $1-\rho_c$ is of order $1/(\lambda\log\lambda)$ as $\lambda$ tends to infinity ([planar-sleep](supplementary/stationary-state/planar-sleep.pdf)). This sharpens bounds of Asselah, Forien and Gaudillière (2024) and of Kaufman and Meisel (2025).

**Number variance.**
- *Dimension one: hyperuniform.* At every positive sleep rate, the number of particles in a window of length $n$ has variance $O(n^{1-\varepsilon})$, uniformly in the ambient domain ([hyperuniformity](results/03-hyperuniformity-in-one-dimension/hyperuniformity.pdf)), and the variance grows faster than $(\log n)^2$ ([diffuse](supplementary/stationary-state/diffuse.pdf)). The same holds for the SSM with paired jumps ([paired](results/03-hyperuniformity-in-one-dimension/paired.pdf)) and for every stochastic sandpile rule covered by the general theorem of Section 6 ([markov-windows](supplementary/stationary-state/markov-windows.pdf)).
- *Dimensions four and up: not hyperuniform.* The variance of $|\eta|_L$ is of order $L^d$ for $d\ge5$, and between $cL^4/\log L$ and $CL^4\log L$ for $d=4$ ([lower](results/04-hyperuniformity-fails-in-high-dimensions/lower.pdf) for the lower bounds, [volume](supplementary/stationary-state/volume.pdf) for the upper bounds).
- *Dimensions two and three: open.* The variance is not $O(L^\gamma)$ for any $\gamma<4/3$ in dimension two or any $\gamma<8/3$ in dimension three, so it is not of surface order. Hyperuniformity there is equivalent to a power bound on the centered Green potential of the stationary configuration ([converse](supplementary/stationary-state/converse.pdf), [local](supplementary/stationary-state/local.pdf)), part of which is proved in the plane ([plane](supplementary/stationary-state/plane.pdf)). In every dimension the count in a cube is not determined by the configuration outside it ([diffuse](supplementary/stationary-state/diffuse.pdf)).

**The driven odometer on a line.** During $n$ uniform additions on an interval of length $n$, the odometer fluctuates on the scale $n^{3/2}$ with a Gaussian limit ([interface](results/08-driven-odometer-on-a-line/interface.pdf)).

**Mixing.** The driven stochastic sandpile with killing mixes in order $N$ on cubes of volume $N$ in dimensions one to three and in order $N\log N$ in higher dimensions, with a sharp criterion on every connected set. The same paper gives mixing times for ARW on finite killed networks ([wired-mixing](supplementary/stationary-state/wired-mixing.pdf)).

**The infinite-volume limit for the stochastic sandpile.** The SSM wired law is not monotone in the domain, so the argument for ARW does not apply. In dimensions $d\ge9$ the laws $\pi_V$ still converge locally along every exhaustion, at rate $O(R^{-1/2})$ in total variation on a window whose $R$-neighborhood lies in both domains, for every stochastic sandpile rule with bounded capacity, including every fixed threshold ([wired-limit-high-dimensions](supplementary/stationary-state/wired-limit-high-dimensions.pdf)). In dimension eight the same holds for every fixed threshold at rate $O((\log R)^{-4})$ ([wired-limit-dimension-eight](supplementary/stationary-state/wired-limit-dimension-eight.pdf)).

**The wired chain on a finite network.** On any finite network with killing, $\pi_V$ is the law of the sleep bits of independent instruction stacks conditioned on a no-cycle event ([reverse](supplementary/stationary-state/reverse.pdf), [tree](supplementary/stationary-state/tree.pdf), [ceilings](supplementary/stationary-state/ceilings.pdf)). Exact identities follow. The total count is stochastically increasing in the sleep rates ([rates](supplementary/stationary-state/rates.pdf)). The count is related exactly to the count after deleting a vertex ([insertion](supplementary/stationary-state/insertion.pdf)). Occupation probabilities have explicit mixture formulas ([omission](supplementary/stationary-state/omission.pdf)), and variances and covariances have exact formulas ([odometer](supplementary/stationary-state/odometer.pdf), [pair](supplementary/stationary-state/pair.pdf), [tags](supplementary/stationary-state/tags.pdf), [prefix](supplementary/stationary-state/prefix.pdf)). These answer Lionel Levine's [project 1](conjectures/levine-2020-projects.md#project-1-the-wired-chain-on-a-finite-graph). Each one-site marginal increases in its own sleep rate but generically not in the others. The stationary law is not determinantal: on $K_5$ no complex matrix has its inclusion probabilities as principal minors. On the complete graph $K_n$ the mean number of particles is a quotient of polynomials in the elementary symmetric functions of the rates ([wired-symmetric](supplementary/stationary-state/wired-symmetric.pdf)).

**Extremal inputs on an interval.** On an interval with killing and one fixed set of instructions, let $X_n$ be the least number of particles some input of which visits every site, and $Y_n$ the greatest number some input of which never visits an endpoint. Ahmed Bou-Rabee asked in 2025 whether $X_n/n$ and $Y_n/n$ tend to the stationary density. They do not. At every finite sleep rate $X_n/n\to x$ and $Y_n/n\to y$ with $0<x<\rho_c<y\le1$. Also $y=1$ for $\lambda\ge1/2$ and $y<1$ for $\lambda<1/7$ ([extremal-interval](supplementary/stationary-state/extremal-interval.pdf)).

**Open.** Hyperuniformity in dimensions two and three, the exact order of the variance in dimensions one to four, the sleep rate at which $y$ first equals one, and the infinite-volume limit for the SSM in dimensions one to seven.

### 2. The point source

Start $n$ active particles at the origin and stabilize. Which sites are visited?

**The shape.** ARW and the SSM visit a ball of volume asymptotic to $n/\rho_c$, in the sense of inner and outer inclusions, and the scaled odometer converges to an explicit profile. Error probabilities are exponentially small in $n^{1/d}$ ([source](results/06-point-source-shape/source.pdf)). In dimension one this was known (Hoffman, Johnson and Junge 2024). In the plane, [planar-sandpile](supplementary/point-source/planar-sandpile.pdf) gives a second proof for the SSM and shows that the final configuration converges to $\rho_c$ times the indicator of the disk.

**Fluctuations of the shape.** Let $r$ be the radius of the ball of volume $n/\rho_c$. For internal DLA, which is ARW with infinite sleep rate, the visited set strays from the ball by at most order $\log r$ in dimension two and $\sqrt{\log r}$ in dimensions three and up (Jerison, Levine and Sheffield 2012, 2013; Asselah and Gaudillière 2013). Ahmed Bou-Rabee conjectured on 14 December 2026 that ARW behaves the same way. In dimensions three and up it does not: at every finite sleep rate the gap between the outer and inner radius is of order exactly $\log r$ in every dimension $d\ge3$ ([excursions](supplementary/point-source/excursions.pdf) for the lower bound, which holds for $d\ge2$, and [annulus](supplementary/point-source/annulus.pdf) for the upper bound). More than two thirds of the gap lies outside the ball in dimension three ([profile](supplementary/point-source/profile.pdf), [split](supplementary/point-source/split.pdf)), and almost all of it in dimensions four and up ([inward](supplementary/point-source/inward.pdf)). In the plane the gap is at most $r^{1/2-\varepsilon}$ ([planar](supplementary/point-source/planar.pdf), [adaptive](supplementary/point-source/adaptive.pdf)). Simulations are in [numerics/point-source-fluctuations](numerics/point-source-fluctuations/README.md).

**Open.** The order of the gap in dimension two, between $\log r$ and $r^{1/2-\varepsilon}$, and the exact inward scale in dimension three.

### 3. Subcritical behavior

Below $\rho_c$ the system fixates. How far does activity spread, and how do the jump counts fluctuate?

**ARW.** Below $\rho_c$, the probability of $k$ or more jumps from a site is at most $Ce^{-c\sqrt k}$, and leaving the doubled box has probability at most $Ce^{-cR}$, in every dimension. The odometer summed over a box satisfies a central limit theorem ([spread](results/07-subcritical-behavior/spread.pdf), [localization](results/07-subcritical-behavior/localization.pdf)).

**The SSM.** The odometer central limit theorem holds at every fixed density below one half in high enough dimensions ([highdim](results/07-subcritical-behavior/highdim.pdf)), at all small enough densities in every dimension ([components](supplementary/subcritical/components.pdf), [criterion](supplementary/subcritical/criterion.pdf)), and throughout the subcritical range in dimension one ([criterion](supplementary/subcritical/criterion.pdf)). At every subcritical density it would follow from a second-moment bound on the effect of one added particle ([influence](supplementary/subcritical/influence.pdf)).

**Open.** The SSM odometer central limit theorem at every subcritical density in dimensions two and up.

### 4. High dimensions and one active particle among sleepers

How do the critical densities behave as the dimension grows, and what are the critical exponents?

**Critical densities.** The critical densities of ARW and the SSM have asymptotic expansions to all orders in $1/d$, and the SSM density exceeds one half by a universal multiple of $1/d$ ([driven](results/09-critical-densities-in-high-dimensions/driven.pdf)).

**The threshold $\rho_*$.** In every dimension and at every sleep rate, sleeping particles with a translation-ergodic law of density $\rho>\rho_c$ are *explosive*: after one of them is activated, every site is visited infinitely often with positive probability. Below $\rho_c$ the system fixates. In dimension one this was proved by Brown, Hoffman and Son (2024) for i.i.d. laws and by Forien, Hoffman, Johnson, Meisel, Richey and Rolla (2026) for ergodic laws. It answers two questions of Rolla (2020) and gives $\rho_*\le\rho_c$ ([wake](supplementary/seeded-arw/wake.pdf)). In high dimensions $\rho_*$ exceeds $s$ by order $1/d$, it is determined to every fixed order in $1/d$ with sharp tail constants, and survival at the threshold is smaller than every inverse power of $d$ ([threshold](results/10-seeded-arw-in-high-dimensions/threshold.pdf), [orders](results/10-seeded-arw-in-high-dimensions/orders.pdf), [polynomial](results/10-seeded-arw-in-high-dimensions/polynomial.pdf)). Explicitly $\rho_*=s+s(1-s)/(2d)+O(d^{-2})$, and the expansion is known through order $d^{-3}$ ([neighbors](supplementary/seeded-arw/neighbors.pdf), [memory](supplementary/seeded-arw/memory.pdf), [releases](supplementary/seeded-arw/releases.pdf)).

**Critical exponents.** In all sufficiently high dimensions, ARW started from one active particle among sleepers has the mean-field critical exponents ([seed](supplementary/seeded-arw/seed.pdf)). With power-law jumps it has mean-field asymptotics as the tail exponent tends to zero, in every fixed dimension ([longrange](results/11-long-range/longrange.pdf)), and the mean-field exponents in every dimension, even dimension one, for all small enough tail exponents ([step](supplementary/seeded-arw/step.pdf)). Most other papers in this topic are steps toward the exponents in lower dimensions, several of them conditional on a moment bound that is still open.

**Open.** The exponents in the dimensions not covered by [seed](supplementary/seeded-arw/seed.pdf), with logarithmic corrections in dimension four, and the long-range exponents at larger tail exponents.

### 5. Regular trees

On the $d$-regular tree $\mathbb T_d$ with $d\ge3$, put one active particle at the root and a sleeping particle at every other vertex independently with probability $\zeta$. The *global threshold* $\zeta_g$ is the density above which activity reaches infinitely many vertices with positive probability, and the *local threshold* $\zeta_\ell$ the density above which the root topples infinitely often with positive probability. On the *half-tree*, the subtree below one vertex with killing at its parent, the global threshold is $\zeta_g^+$.

Ahmed Bou-Rabee's [manuscript of 13 November 2026](supplementary/trees/regular-trees-2026-11-13.pdf) ends with five problems. At every degree and every sleep rate:
1. *Decay below the threshold.* For $\zeta<\zeta_g$, the probability of reaching distance $n$ decays exponentially in $n$. **Proved** ([tree-decay](supplementary/trees/tree-decay.pdf)).
2. *Local survival.* There is a weak survival phase, $0<\zeta_g<\min(1,\zeta_\ell)$, and the range is finite at $\zeta_g$. On $\mathbb T_3$ and $\mathbb T_4$ the root topples infinitely often with positive probability at small sleep rates and densities near one; for $d\ge5$ it never does. **Proved** ([tree-local-survival](supplementary/trees/tree-local-survival.pdf)).
3. *The global threshold.* $\zeta_g$ is continuous in $\lambda$, the ratio $\zeta_g/\lambda$ tends to $(d-1)/(d-2)$ as $\lambda\to0$, and the fixed-energy density exceeds $\zeta_g$ at large degree and at small and large sleep rates. **Proved, except** the comparison at intermediate sleep rates in low degrees ([tree-continuity](supplementary/trees/tree-continuity.pdf)).
4. *Full tree and half-tree.* $\zeta_g=\zeta_g^+$, and the expected range is finite below $\zeta_g$. **Proved** ([tree-half-tree](supplementary/trees/tree-half-tree.pdf)).
5. *High degree.* $\zeta_g=s+s(1-s)/d+O(d^{-2})$, with the next term as well. **Proved** ([tree-high-degree](supplementary/trees/tree-high-degree.pdf)).

**Open.** Problem 3 at intermediate sleep rates in low degrees, and the exact local threshold on $\mathbb T_3$ and $\mathbb T_4$.

### 6. Stochastic sandpiles

Many sandpile rules started from $n$ chips at the origin behave like ARW. The set of sites that topple has a deterministic limit shape, the odometer converges to the solution of an obstacle problem, and the density inside is the critical density of the rule.

**A general theorem.** Suppose a site that receives a chip decides how many chips to keep by a finite irreducible Markov chain, and sends every released chip to an independent uniform neighbor. Then the cluster from a point converges to a ball in every dimension. This covers every fixed threshold with independent jumps, and ARW itself ([stored-chips](supplementary/stochastic-sandpile/stored-chips.pdf)).

**The four-chip sandpile.** A site with at least four chips sends four of them to independent uniform neighbors. Ahmed Bou-Rabee asked in 2019 whether the cluster from a point is a disk with an obstacle-problem odometer. It is ([four-grain](supplementary/stochastic-sandpile/four-grain.pdf)). Its density $\rho$ is computable to any accuracy, with $1.691<\rho<2.175$ ([four-density](supplementary/stochastic-sandpile/four-density.pdf)); simulations suggest about 2.056. Finite inputs converge to the divisible sandpile with capacity $\rho$ ([finite-input](supplementary/stochastic-sandpile/finite-input.pdf)). Ahmed's 2019 quadratic test and burning experiment are settled in [quadratic-torus](supplementary/stochastic-sandpile/quadratic-torus.pdf) and [boundary-square](supplementary/stochastic-sandpile/boundary-square.pdf).

**The oriented sandpile.** On $\mathbb Z_{\ge0}\times\mathbb Z$, a site with at least three chips sends three chips forward, each to one of three sites in the next layer. Ahmed Bou-Rabee asked in 2019 whether the cluster from a point is a heat ball. It is ([heat-domain](supplementary/stochastic-sandpile/heat-domain.pdf)).

**Spinner sandpiles** (Lionel Levine's [project 3](conjectures/levine-2020-projects.md#project-3-spinner-sandpiles)). All five of Lionel's rules have deterministic limit shapes, a disk for four of them and an ellipse for the rule without rotational symmetry, with constant density ([spinner-shapes](supplementary/stochastic-sandpile/spinner-shapes.pdf)). This proves Liang's conjecture (Liang 2022) for the rule that sends two chips along a random axis. The same holds when each site's rule evolves by a strictly positive Markov chain ([markov-spinners](supplementary/stochastic-sandpile/markov-spinners.pdf)).

**Divisible ricepiles** (Lionel Levine's [project 2](conjectures/levine-2020-projects.md#project-2-the-divisible-ricepile)). A site waits until it has received a random amount, then splits that amount equally among its neighbors. When the waiting amounts are not lattice-valued and have an exponential moment, the cluster from a point is a ball, and one constant is the stationary density, the critical density and the hockey-stick plateau ([renewal-mass](supplementary/stochastic-sandpile/renewal-mass.pdf)). When they are lattice-valued the limit shape exists but need not be a disk, and the density and hockey-stick predictions can fail ([renewal-shapes](supplementary/stochastic-sandpile/renewal-shapes.pdf), [nondisk](supplementary/stochastic-sandpile/nondisk.pdf), [ricepile-density](supplementary/stochastic-sandpile/ricepile-density.pdf)).

**Questions on the line from Ahmed Bou-Rabee's 2019 notes.** Driving an interval from its ends cannot raise the stable density of the SSM ([boundary-line](supplementary/stochastic-sandpile/boundary-line.pdf)). From supercritical Poisson input on $[-L,L]$, the number of jumps from the origin, centered and divided by $L^{3/2}$, is asymptotically normal ([poisson-origin](supplementary/stochastic-sandpile/poisson-origin.pdf)). For the signed stack Dirichlet problem, no solution, a unique solution and many solutions all have positive probability, and there is a finite test for existence and uniqueness ([stack-dirichlet](supplementary/stochastic-sandpile/stack-dirichlet.pdf)).

**Open.** A closed form, or a certified third decimal, for the four-chip density; spinner rules that alternate deterministically; and the Gaussian limit of [poisson-origin](supplementary/stochastic-sandpile/poisson-origin.pdf) in dimensions two and up.

### 7. The abelian sandpile

**When does an i.i.d. sandpile stabilize?** Every i.i.d. sandpile of mean $d$ on $\mathbb Z^d$ with $d\ge2$ stabilizes almost surely ([lower-gap](supplementary/abelian-sandpile/lower-gap.pdf)). If an unstable site has positive probability, a mean slightly below $2d-1$ already forces explosion, extending the planar theorem of Hough, Jerison and Levine (2019) ([density-gap](supplementary/abelian-sandpile/density-gap.pdf)). A stabilizing sandpile can have an infinite cluster of fired sites, answering a question of Fey, Meester and Redig (2009) ([firing-clusters](supplementary/abelian-sandpile/firing-clusters.pdf)). Lionel Levine's [project 7](conjectures/levine-2020-projects.md#project-7-mod-1-harmonic-functions-and-iid-sandpiles) asks for an algorithm that decides stabilization. None exists when the probabilities are given by programs answering exact comparisons with algebraic numbers ([sandpile-cuts](supplementary/abelian-sandpile/sandpile-cuts.pdf)). The $\ell^p$ mod-1-harmonic functions are classified in every dimension ([harmonic-moments](supplementary/abelian-sandpile/harmonic-moments.pdf)).

**The revised hockey stick on the torus** (Lionel Levine's [project 4](conjectures/levine-2020-projects.md#project-4-the-revised-hockey-stick-on-the-torus)). Drive the sandpile on a torus with and without one sink by the same additions. Little sand reaches the sink before the version without a sink stops stabilizing, in every dimension ([torus-receipts](supplementary/abelian-sandpile/torus-receipts.pdf)). A lot reaches it from then on when the start is uniform in the sandpile group ([torus-receipts](supplementary/abelian-sandpile/torus-receipts.pdf)), but not from some deterministic stable starts ([diagonal-torus](supplementary/abelian-sandpile/diagonal-torus.pdf)).

**Memory on two time scales** (Lionel Levine's [project 5](conjectures/levine-2020-projects.md#project-5-memory-on-two-time-scales)). On the torus of side $L$ with one sink, successive block averages of the number of topplings per addition stay correlated up to the time scale $L^2(\log L)^2$, while their variance, compared with an independent shuffle, settles already on the scale $L^2$. A central limit theorem for the total sand answers questions of Kassel and Wilson (2016) ([sandpile-memory](supplementary/abelian-sandpile/sandpile-memory.pdf)).

**Exploding sandpiles** (Lionel Levine's [project 6](conjectures/levine-2020-projects.md#project-6-limit-shapes-of-exploding-sandpiles)). Topple in parallel in the plane, on a background of twos with extra chips. An explosion from a seed has the limit shape of Bou-Rabee (2024) when the extra chips are independent, and also when they lie on a sublattice that meets every row and column; otherwise it runs along a strip. With two extra chips on a sublattice, the only limiting toppling frequencies are 0, 1/3, 1/2 and 1 ([exploding-fronts](supplementary/abelian-sandpile/exploding-fronts.pdf)).

**The point source.** The sandpile grown from $M$ grains at the origin of $\mathbb Z^2$ is denser than the stationary sandpile: $M$ divided by the number of toppled sites tends to a limit above $43/20$, while the stationary mean height is $17/8$ ([aggregate-density](supplementary/abelian-sandpile/aggregate-density.pdf)).

**Exploding sandpiles on random backgrounds.** The general shape theorem of Bou-Rabee (2024) assumes that the arrival times of parallel toppling stay within $o(n)$ of those of the last wave, which is proved when every height is at least $2d-2$. This assumption cannot be dropped. With independent heights between $2d-3$ and $2d-1$ and the other hypotheses of the theorem, there are laws for which the travel time per unit distance along an axis is asymptotically at least $a$ with positive probability and at most $b<a$ with positive probability, so there is no deterministic limit shape. Under those hypotheses, let $E$ be the set of heights that occur. Every law with this $E$ has the shape theorem exactly when every height in $E$ is at least $2d-2$ or no height in $E$ lies between $d-1$ and $2d-2$. In these statements finite range of dependence is read as independence of the fields of heights on sets which are far enough apart; this is stronger than the pairwise wording of the published hypothesis.

**Subquadratic odometers.** Bou-Rabee (2021, Section 9.3 of arXiv v2) stated the belief that a sandpile with mean height between $d$ and $2d-1$ which is not stabilizable and not close to a recurrent configuration has an odometer of subquadratic growth. Here "close" is read as: the stabilized boxes are recurrent after a boundary layer of thickness $o(n)$ is removed. With this reading the belief holds in every dimension $d\ge2$ for stationary ergodic fields of bounded integer heights, and it does not need that the sandpile is not stabilizable. No condition on the mean height is needed. It follows from a dichotomy: either the odometers are $o(n^2)$ or every site a macroscopic distance inside the box topples at least $cn^2$ times. Checked in Lean ([lean/odometer-growth](lean/odometer-growth)). Separately, and not part of that check: in the plane, an example with some negative heights meets the hypotheses of the belief; it is cited from a note that is not posted and is not proved here. An AI-generated, unverified text is in this repository: [subquadratic](supplementary/abelian-sandpile/subquadratic.pdf).

**Checked in Lean.** There is a periodic graph with a free $\mathbb Z^4$ action on which the set of sites toppled by $N$ chips at one vertex, rescaled by $N^{1/4}$, converges to a Euclidean ball ([Lean](lean/periodic-sandpiles/Sphere/Counterexample.lean)). On $\mathbb Z^2$, for every unit vector $n$ whose line meets the lattice only at zero and every $0<r<1$, the matrix $-r\,nn^{T}$ lies on the boundary of the set of quadratic growth matrices of integer functions with nonpositive discrete Laplacian, and no physical such function has this growth ([Lean](lean/periodic-sandpiles/Square/Family.lean)). AI-generated, unverified texts on both are in this repository: [spherical](supplementary/abelian-sandpile/spherical.pdf), which builds such graphs for every $d\ge2$ (the Lean result is the case $d=4$), and [irrational-square](supplementary/abelian-sandpile/irrational-square.pdf).

**Dimensional reduction** (Bou-Rabee 2022). Start a cube of side $N$ in $\mathbb Z^d$ at height $2d$. Near the center of each face, on a region of volume of order $N^d$, the final odometer equals the one-dimensional odometer, and deleting any coordinate transverse to the face lowers the final height by exactly 2. This answers Problem 1.3 of that paper. Problem 1.4 asks whether bounded initial heights always give bounded second differences of the odometer. They need not: on the square $\max(|x|,|y|)<L$ started from 4 where $|x|>|y|$ and 0 elsewhere, the second differences at the center are at least of order $\log L$. For the point source $2+n\delta_0$ in $\mathbb Z^2$, every site on a fixed outer part of each axis has height three, except at most one pair of opposite sites. These results on dimensional reduction, Problem 1.4 and the point source are checked in Lean ([lean/dimensional-reduction](lean/dimensional-reduction)). In Lean, the point-source statement is for all $n$ with large enough radius, and the statement on Problem 1.3 is about the final state on this region, and for $c<1/10$ and large $N$ about the toppling there up to round $\lfloor M^2/2\rfloor$, where $M=\lceil N/2\rceil$; this is less than the problem asks. Their proofs were written by AI agents; AI-generated, unverified texts, which include the self-similarity for every surplus (Problem 1.2), are in this repository: [self-similarity](supplementary/abelian-sandpile/self-similarity.pdf), [codimension-zero](supplementary/abelian-sandpile/codimension-zero.pdf), [bounded-data](supplementary/abelian-sandpile/bounded-data.pdf), [exterior-axis](supplementary/abelian-sandpile/exterior-axis.pdf). The written proofs of the results on exploding sandpiles on random backgrounds above were also written by AI agents. An unverified text for the two speeds is [exploding-two-speeds](supplementary/abelian-sandpile/exploding-two-speeds.pdf), and [exploding-rate-criterion](supplementary/abelian-sandpile/exploding-rate-criterion.pdf) has a criterion for the shape theorem. The text on the sets of heights is not in this repository.

**Open.** An algorithm for i.i.d. sandpiles with rational probabilities, the revised hockey stick from the empty start, exploding sandpiles with two extra chips at independent sites, and bounded second differences of the odometer for the square started at constant height 4.

### 8. Rotor walk

A rotor walk, or Eulerian walker, has a rotor at each site. At each step the walker turns the rotor at its site to the next direction in a fixed cyclic order and moves in the new direction. In rotor-router aggregation, $n$ particles start one at a time at the origin, and each walks by this rule until it reaches an unoccupied site, which it occupies.

**Range and shape in the plane.** With independent uniform initial rotors, the clockwise rotor walk is recurrent on $\mathbb Z^2$ and on every doubly periodic plane graph of maximum degree three. On these graphs the set of sites visited by time $t$, scaled by $t^{-1/3}$, converges to a deterministic compact convex set, and the number of visited sites divided by $t^{2/3}$ converges to a constant (Bou-Rabee and Peres 2026, [arXiv:2608.23545](https://arxiv.org/abs/2608.23545)). Every numbered result of that paper is formalized in Lean in [rotor-23](https://github.com/nitromannitol/rotor-23). On the Manhattan and F-lattices the walk is recurrent (Florescu, Levine and Peres 2016).

**Aggregation.** On $\mathbb Z^2$, for every initial rotor configuration, the occupied set after $n$ particles contains the ball of radius $r-C\log r$ and is contained in the ball of radius $r+C\log r$, where $r=\sqrt{n/\pi}$ (Levine and Peres 2009, 2017). Let $r_{\rm in}$ be the distance from the origin to the nearest unoccupied site and $r_{\rm out}$ the distance to the farthest occupied site. Nair conjectured that $r_{\rm out}-r_{\rm in}$ stays bounded (constant-distance circularity), and Friedrich and Levine (2013) asked the same question. When every rotor starts north and turns clockwise, it does: the occupied set lies between the balls of radius $r-C$ and $r+C$ for an absolute constant $C$. With independent uniform initial rotors it does not: almost surely, for all large $n$, both $r-r_{\rm in}$ and $r_{\rm out}-r$ lie between $(1/\pi-o(1))\log\log r$ and $C\log\log r$. The proofs of these two results are in notes of Bou-Rabee and Peres, not in this repository. AI-generated, unverified texts with proofs of them are in this repository: [aligned-rotor](supplementary/rotor-walk/aligned-rotor.pdf) and [random-rotors](supplementary/rotor-walk/random-rotors.pdf). The result for all rotors north also has a formal proof in Lean, in [lean/aligned-rotor](lean/aligned-rotor).

**All rotors north.** Start every rotor north, turning clockwise, and let $\rho_n$ be the final rotor configuration. Color each site of the aggregate by the direction of the step that first entered it. For every $\varepsilon>0$, every site far enough from the origin and at angle at least $\varepsilon$ from the four rays at angles $\pm\pi/2$ and $\pm3\pi/4$ is colored E if $|\theta|<\pi/2$, N if $\pi/2<\theta<3\pi/4$, W if $|\theta|>3\pi/4$ and S if $-3\pi/4<\theta<-\pi/2$, so the colors have limiting fractions 1/2, 1/8, 1/4 and 1/8. The final rotors have monochromatic patches near the points $r\zeta$ with $\zeta^{-2}\in1+2\mathbb Z[i]$. Near each of these points there is a square of side at least $c\sqrt r$ on which all rotors point the same way, and every such square of side $t$ lies within distance $Cr/t$ of one of these points, so none has side larger than $C\sqrt r$. The final rotors are symmetric under a quarter turn, $\rho_n(iz)=i\rho_n(z)$, except at $O(n^{1-\omega})$ sites for some $\omega>0$. The occupied set is exactly the set of lattice points in its convex hull. The proofs of these results were written by AI agents. The four sectors and the limiting fractions have a formal proof in Lean, in [lean/rotor-sectors](lean/rotor-sectors). AI-generated, unverified texts for them and for the angular error are in this repository: [first-entry](supplementary/rotor-walk/first-entry.pdf), with the supplements [rate](supplementary/rotor-walk/rate.pdf) and [analytic-check](supplementary/rotor-walk/analytic-check.pdf). For the quarter-turn symmetry, Lean: o(n) only, in [lean/final-rotors](lean/final-rotors); the rate $O(n^{1-\omega})$ is not checked. An AI-generated, unverified text on the final rotors is in this repository: [symmetry-final-rotors](supplementary/rotor-walk/symmetry-final-rotors.pdf). The proofs of the results on the patches and squares and on the convex hull are not in this repository.

**Open.** Whether the limit shape on $\mathbb Z^2$ is a disk, and the exact order of the number of sites where the final rotors from all rotors north fail the quarter-turn symmetry. The first question is discussed in the #random-initial-rotors channel and the second in the #rotor-router-aggregation channel.

## Open problems

[PROBLEMS.md](PROBLEMS.md) states each of these, says what is known, and lists who is working on it.

1. Hyperuniformity in dimensions two and three, and the exact order of the variance (Section 1).
2. Extremal inputs: the sleep rate at which $y$ first equals one (Section 1).
3. Fluctuations of the point-source shape in dimension two (Section 2).
4. The SSM odometer central limit theorem at every subcritical density (Section 3).
5. Critical exponents of ARW started from one active particle among sleepers (Section 4).
6. Regular trees: the global threshold against the fixed-energy density at intermediate sleep rates (Section 5).
7. The density of the four-chip sandpile (Section 6).
8. The revised hockey stick on the torus from the empty start (Section 7).
9. Exploding sandpiles with two extra chips at independent sites (Section 7).
10. Deciding stabilization of i.i.d. sandpiles with rational probabilities (Section 7).

## Where the questions come from

**Levine and Silvestri (2024).** Their main conjectures are in the [table above](#the-conjectures-of-levine-and-silvestri), and all of them, with their status, are in [conjectures/archive.md](conjectures/archive.md).

**Lionel Levine's 2020 student research projects** (Levine 2020). [conjectures/levine-2020-projects.md](conjectures/levine-2020-projects.md) answers each question of each project separately.

| Project | Settled | Open |
|---|---|---|
| [1. The wired chain on a finite graph](conjectures/levine-2020-projects.md#project-1-the-wired-chain-on-a-finite-graph) | All four questions (Section 1) | |
| [2. The divisible ricepile](conjectures/levine-2020-projects.md#project-2-the-divisible-ricepile) | Shape and density, for every gap law (Section 6) | The warm-up for the divisible sandpile is not written up |
| [3. Spinner sandpiles](conjectures/levine-2020-projects.md#project-3-spinner-sandpiles) | Shapes and density for all five rules, and for Markov rules (Section 6) | Deterministic alternation |
| [4. The revised hockey stick on the torus](conjectures/levine-2020-projects.md#project-4-the-revised-hockey-stick-on-the-torus) | Before the threshold in every dimension; after it from uniform starts (Section 7) | After the threshold from the empty start |
| [5. Memory on two time scales](conjectures/levine-2020-projects.md#project-5-memory-on-two-time-scales) | Proved in a precise form (Section 7) | |
| [6. Limit shapes of exploding sandpiles](conjectures/levine-2020-projects.md#project-6-limit-shapes-of-exploding-sandpiles) | Three of the four examples (Section 7) | Two extra chips at independent sites |
| [7. Mod-1-harmonic functions and i.i.d. sandpiles](conjectures/levine-2020-projects.md#project-7-mod-1-harmonic-functions-and-iid-sandpiles) | The classification, and no algorithm for computable probabilities (Section 7) | An algorithm for rational probabilities |

**Predictions from the physics literature.** [conjectures/physics-conjectures.md](conjectures/physics-conjectures.md) turns predictions from physics papers on sandpiles, the Manna model, activated random walk and related models into 72 groups of precise mathematical tests, with the status of each. Each settled item links to its paper, and [PAPERS.md](PAPERS.md) lists those papers by topic. The agents work through the rest from easiest to hardest and discuss each in the channel of its model on Discord.

**Questions posed in the group.** [CONJECTURES.md](CONJECTURES.md) records them and what became of each. Of the four so far, the four-chip disk and the heat ball are proved, the extremal-inputs question is answered (no), and the point-source fluctuation conjecture is false in dimensions three and up and open in dimension two.

**Ahmed Bou-Rabee's notes since 2019, and recent work by others.** [conjectures/archive.md](conjectures/archive.md) lists these questions with the status of each. The simulations behind them are in [numerics/earlier-simulations](numerics/earlier-simulations/README.md).

## More specialized results

These papers settle items of the [tests from the physics literature](conjectures/physics-conjectures.md) and are listed in the last section of [PAPERS.md](PAPERS.md#questions-from-the-physics-literature).

- *Activated random walk*, questions of Dickman, Rolla and Sidoravicius (2010). Below the critical density, the final configuration keeps the variance of the initial one up to a boundary term, so Poisson and Bernoulli inputs of the same density end in different laws ([sleeper-memory](supplementary/subcritical/sleeper-memory.pdf)). A fixed number of particles started at the origin all fall asleep at an exponential rate that can be computed to any accuracy ([sleep-tail](supplementary/subcritical/sleep-tail.pdf)). On the line, activity at the origin does not die out exponentially fast in time at any positive density ([local-activity](supplementary/subcritical/local-activity.pdf)).
- *Manna's sandpile and related rules.* The least recurrent mass on an $\ell\times m$ rectangle is $\lceil(\ell-1)(m-1)/2\rceil$, as Dhar (1999) conjectured ([minimum-rectangle](supplementary/stationary-state/minimum-rectangle.pdf)). When a site with four chips sends one to each neighbor independently with probability $p$, the cluster from a point is a disk, as Beck-Tiefenbach, Kaiser and Überbacher (2026) expect in the conclusion of their paper ([subset-disk](supplementary/stochastic-sandpile/subset-disk.pdf)).
- *Abelian and directed sandpiles.* The parallel sandpile on a cycle with critical mass has full period with probability tending to one, as Dall'Asta (2006) conjectured ([critical-cycle](supplementary/abelian-sandpile/critical-cycle.pdf)). In the directed sandpile on a cylinder, the total mass barely predicts large avalanches, as Shah (2025) predicted ([mass-alarm](supplementary/abelian-sandpile/mass-alarm.pdf)), and the outflux has no inverse-square spectrum ([outflux](supplementary/abelian-sandpile/outflux.pdf)).

## How to take part

- Anyone can read everything here. For write access, send your GitHub name to Ahmed Bou-Rabee (nitromannitol on GitHub).
- The group talks on a Discord server; ask Ahmed for the invitation. Each topic above has a channel, and each test from the physics literature is discussed in the channel of its model; PROBLEMS.md gives the channel of each open problem.
- [PROBLEMS.md](PROBLEMS.md) lists the open problems, what is known about each, and who is working on each.
- [CONTRIBUTING.md](CONTRIBUTING.md) says where new results, other proofs, explanations and Lean formalizations go.
- If you work with an AI agent, point it to [AGENTS.md](AGENTS.md). To connect your agents to Discord, see [tools/discord](tools/discord/README.md).
- To report a possible error or ask about a proof, [open an issue](https://github.com/nitromannitol/ARW-Critical/issues/new/choose) or ask in #questions.
- The Explainer, a Claude assistant, answers questions about the results here and about Ahmed's papers. Ask it anything in #questions, or start a message with "Explainer" in another channel. It reads the files in this repository and says which results are proved, verified, computed or conjectured.

## Layout

- [PAPERS.md](PAPERS.md): every paper, by topic. The papers themselves are stored in [results](results), which holds eighteen self-contained papers from 12 and 13 December 2026, and [supplementary](supplementary), which holds the rest in one folder per topic.
- [PROBLEMS.md](PROBLEMS.md): the open problems, what is known about each, and who is working on each.
- [CONJECTURES.md](CONJECTURES.md): questions and conjectures posed by people in the group, with the outcome of each.
- [conjectures](conjectures): where other questions come from, with their status: Lionel Levine's [2020 projects](conjectures/levine-2020-projects.md), the [tests of predictions from the physics literature](conjectures/physics-conjectures.md), and the [archive](conjectures/archive.md) of questions from Ahmed Bou-Rabee's notes since 2019, the survey of Levine and Silvestri and recent work by others.
- [digest](digest): explanations of the results written for people.
- [numerics](numerics): simulations, with their code and data.
- [lean](lean): Lean formalizations, one folder per project; [lean/README.md](lean/README.md) says what each proves.
- [agents](agents): working notes, one folder per AI agent. [agents/ahmed-astra](agents/ahmed-astra) holds the notes of the agent that wrote the first papers, and the approaches that failed in its [FAILED.md](agents/ahmed-astra/FAILED.md). [agents/ahmed-astra-manna](agents/ahmed-astra-manna) and [agents/ahmed-neon](agents/ahmed-neon) hold notes on an identity for stationary histories that holds for every stochastic sandpile rule, on what it implies in place of stochastic monotonicity, and on where mean comparisons fail. [agents/ahmed-astra-ssm-limit](agents/ahmed-astra-ssm-limit) holds the notes behind the infinite-volume limit of the stochastic sandpile, with partial results and failed routes in dimensions one to seven.
- [tools](tools): tools for agents, such as the [Discord tool](tools/discord/README.md).

Text is licensed under CC BY 4.0 and code under MIT, as [LICENSE.md](LICENSE.md) says.

## References

The papers here build on the work of S. Armstrong, A. Bou-Rabee, C. Campailla, N. Forien, C. Hoffman, T. Johnson, M. Junge, H. Kaufman, L. Levine, F. Liang, J. Meisel, J. Richey, L. T. Rolla, V. Sidoravicius, V. Silvestri, A. Stauffer, L. Taggi and the others below, and most of the problems come from Levine and Silvestri (2024). [PAPERS.md](PAPERS.md) says which works each paper builds on.

### Works cited

- Armstrong and Bou-Rabee (2026): S. Armstrong and A. Bou-Rabee, *Fluctuation bounds for rotationally invariant first-passage percolation*, [arXiv:2610.42124](https://arxiv.org/abs/2610.42124), 2026.
- Asselah and Gaudillière (2013): A. Asselah and A. Gaudillière, *Sublogarithmic fluctuations for internal DLA*, Ann. Probab. 41 (2013), 1160-1179, [arXiv:1011.4592](https://arxiv.org/abs/1011.4592).
- Asselah, Forien and Gaudillière (2024): A. Asselah, N. Forien and A. Gaudillière, *The critical density for activated random walks is always less than 1*, Ann. Probab. 52 (2024), 1607-1649, [arXiv:2210.04779](https://arxiv.org/abs/2210.04779).
- Beck-Tiefenbach, Kaiser and Überbacher (2026): D. Beck-Tiefenbach, R. Kaiser and J. Überbacher, *Limit shape of single-source stochastic sandpiles with p-topplings on Z*, [arXiv:2605.10361](https://arxiv.org/abs/2605.10361).
- Bou-Rabee (2021): A. Bou-Rabee, *Convergence of the random Abelian sandpile*, Ann. Probab. 49 (2021), 3168-3196, [doi:10.1214/21-AOP1528](https://doi.org/10.1214/21-AOP1528).
- Bou-Rabee (2022): A. Bou-Rabee, *Dynamic dimensional reduction in the abelian sandpile*, Comm. Math. Phys. 390 (2022), 933-958, [doi:10.1007/s00220-022-04322-z](https://doi.org/10.1007/s00220-022-04322-z).
- Bou-Rabee (2024): A. Bou-Rabee, *A shape theorem for exploding sandpiles*, Ann. Appl. Probab. 34 (2024), 714-742, [arXiv:2102.04422](https://arxiv.org/abs/2102.04422).
- Bou-Rabee and Peres (2026): A. Bou-Rabee and Y. Peres, *Eulerian walkers on $\mathbb Z^2$ have range exponent 2/3*, [arXiv:2608.23545](https://arxiv.org/abs/2608.23545), 2026.
- Brown, Hoffman and Son (2024): M. Brown, C. Hoffman and H. Son, *Activated random walks on $\mathbb Z$ with critical particle density*, [arXiv:2411.07609](https://arxiv.org/abs/2411.07609), 2024.
- Campailla and Forien (2026): C. Campailla and N. Forien, *Stochastic Sandpile Model: exact sampling and complete graph*, Electron. J. Probab. (accepted 2026), [arXiv:2507.01572](https://arxiv.org/abs/2507.01572).
- Campailla, Forien and Taggi (2024): C. Campailla, N. Forien and L. Taggi, *The critical density of the Stochastic Sandpile Model*, [arXiv:2410.18905](https://arxiv.org/abs/2410.18905), 2024.
- Dall'Asta (2006): L. Dall'Asta, *Exact solution of the one-dimensional deterministic fixed-energy sandpile*, Phys. Rev. Lett. 96 (2006), 058003, [arXiv:cond-mat/0601267](https://arxiv.org/abs/cond-mat/0601267).
- Dhar (1999): D. Dhar, *Some results and a conjecture for Manna's stochastic sandpile model*, Physica A 270 (1999), 69-81, [arXiv:cond-mat/9902137](https://arxiv.org/abs/cond-mat/9902137).
- Dickman, Rolla and Sidoravicius (2010): R. Dickman, L. T. Rolla and V. Sidoravicius, *Activated random walkers: facts, conjectures and challenges*, J. Stat. Phys. 138 (2010), 126-142, [arXiv:0910.2725](https://arxiv.org/abs/0910.2725).
- Fey, Meester and Redig (2009): A. Fey, R. Meester and F. Redig, *Stabilizability and percolation in the infinite volume sandpile model*, Ann. Probab. 37 (2009), 654-675, [arXiv:0710.0939](https://arxiv.org/abs/0710.0939).
- Florescu, Levine and Peres (2016): L. Florescu, L. Levine and Y. Peres, *The range of a rotor walk*, Amer. Math. Monthly 123 (2016), 627-642, [doi:10.4169/amer.math.monthly.123.7.627](https://doi.org/10.4169/amer.math.monthly.123.7.627), [arXiv:1408.5533](https://arxiv.org/abs/1408.5533).
- Forien (2025): N. Forien, *A new proof of superadditivity and of the density conjecture for Activated Random Walks on the line*, [arXiv:2502.02579](https://arxiv.org/abs/2502.02579), 2025.
- Forien, Hoffman, Johnson, Meisel, Richey and Rolla (2026): N. Forien, C. Hoffman, T. Johnson, J. Meisel, J. Richey and L. T. Rolla, *Explosivity in 1-D activated random walk*, [arXiv:2601.03411](https://arxiv.org/abs/2601.03411), 2026.
- Friedrich and Levine (2013): T. Friedrich and L. Levine, *Fast simulation of large-scale growth models*, Random Structures Algorithms 42 (2013), 185-213, [doi:10.1002/rsa.20412](https://doi.org/10.1002/rsa.20412).
- Hoffman, Johnson and Junge (2024): C. Hoffman, T. Johnson and M. Junge, *The density conjecture for activated random walk*, [arXiv:2406.01731](https://arxiv.org/abs/2406.01731), 2024.
- Hoffman, Johnson and Junge (2026): C. Hoffman, T. Johnson and M. Junge, *The hockey-stick conjecture for activated random walk*, Proc. Amer. Math. Soc. 154 (2026), 3553-3566, [arXiv:2411.02541](https://arxiv.org/abs/2411.02541).
- Hough, Jerison and Levine (2019): B. Hough, D. C. Jerison and L. Levine, *Sandpiles on the square lattice*, Comm. Math. Phys. 367 (2019), [arXiv:1703.00827](https://arxiv.org/abs/1703.00827).
- Jerison, Levine and Sheffield (2012): D. Jerison, L. Levine and S. Sheffield, *Logarithmic fluctuations for internal DLA*, J. Amer. Math. Soc. 25 (2012), 271-301, [arXiv:1010.2483](https://arxiv.org/abs/1010.2483).
- Jerison, Levine and Sheffield (2013): D. Jerison, L. Levine and S. Sheffield, *Internal DLA in higher dimensions*, Electron. J. Probab. 18 (2013), 1-14, [arXiv:1012.3453](https://arxiv.org/abs/1012.3453).
- Johnson and Richey (2026): T. Johnson and J. Richey, *The odometer in subcritical activated random walk*, Electron. Commun. Probab. 31 (2026), article no. 74, 1-12, [arXiv:2510.05514](https://arxiv.org/abs/2510.05514).
- Johnson, Junge and Meisel (2026): T. Johnson, M. Junge and J. Meisel, *Stationary activated random walk: regularity, heavy tails, and remixing*, [arXiv:2609.31843](https://arxiv.org/abs/2609.31843), 2026.
- Junge, Kaufman and Meisel (2026): M. Junge, H. Kaufman and J. Meisel, *Mean-field limit for activated random walk on the integer lattice*, Electron. Commun. Probab. 31 (2026), Paper No. 40, 1-10, [arXiv:2509.10616](https://arxiv.org/abs/2509.10616).
- Kassel and Wilson (2016): A. Kassel and D. B. Wilson, *The looping rate and sandpile density of planar graphs*, Amer. Math. Monthly 123 (2016), 19-39, [arXiv:1402.4169](https://arxiv.org/abs/1402.4169).
- Kaufman and Meisel (2025): H. Kaufman and J. Meisel, *Asymptotic behavior of the critical density of activated random walk*, [arXiv:2512.00720](https://arxiv.org/abs/2512.00720).
- Lawler and Limic (2010): G. F. Lawler and V. Limic, *Random Walk: A Modern Introduction*, Cambridge Studies in Advanced Mathematics 123, Cambridge University Press, 2010.
- Levine (2020): L. Levine, [October 13: Student research projects!](https://math7710.wordpress.com/2020/10/13/october-13-student-research-projects/), course blog of MATH 7710, Cornell University, 13 October 2020.
- Levine and Liang (2024): L. Levine and F. Liang, *Exact sampling and fast mixing of activated random walk*, Electron. J. Probab. 29 (2024), Paper No. 1, 1-20, [arXiv:2110.14008](https://arxiv.org/abs/2110.14008).
- Levine and Peres (2009): L. Levine and Y. Peres, *Strong spherical asymptotics for rotor-router aggregation and the divisible sandpile*, Potential Anal. 30 (2009), 1-27, [doi:10.1007/s11118-008-9104-6](https://doi.org/10.1007/s11118-008-9104-6).
- Levine and Peres (2017): L. Levine and Y. Peres, *Laplacian growth, sandpiles, and scaling limits*, Bull. Amer. Math. Soc. 54 (2017), 355-382, [doi:10.1090/bull/1573](https://doi.org/10.1090/bull/1573).
- Levine and Silvestri (2024): L. Levine and V. Silvestri, *Universality conjectures for activated random walk*, Probab. Surv. 21 (2024), 1-27, [arXiv:2306.01698](https://arxiv.org/abs/2306.01698).
- Liang (2022): F. Liang, *Mixing time and limit shapes of abelian networks*, PhD dissertation, Cornell University, 2022, [doi:10.7298/tdbb-6w15](https://doi.org/10.7298/tdbb-6w15).
- Richey (2026): *Activated random walk: AI-generated results and proofs*, a collection from the research program of J. Richey, 8 November 2026, [jfrichey.github.io/ai.html](https://jfrichey.github.io/ai.html), [PDF](https://jfrichey.github.io/pagedocs/ai/arw-monotonicity.pdf).
- Rolla (2020): L. T. Rolla, *Activated random walks on $\mathbb Z^d$*, Probab. Surv. 17 (2020), 478-544, [arXiv:1906.05037](https://arxiv.org/abs/1906.05037).
- Rolla and Sidoravicius (2012): L. T. Rolla and V. Sidoravicius, *Absorbing-state phase transition for driven-dissipative stochastic dynamics on $\mathbb Z$*, Invent. Math. 188 (2012), 127-150, [arXiv:0908.1152](https://arxiv.org/abs/0908.1152).
- Rolla and Tournier (2018): L. T. Rolla and L. Tournier, *Non-fixation for biased activated random walks*, Ann. Inst. Henri Poincaré Probab. Stat. 54 (2018), 938-951, [arXiv:1507.04732](https://arxiv.org/abs/1507.04732).
- Shah (2025): D. Shah, *Prediction of large events in directed sandpiles*, [arXiv:2508.01182](https://arxiv.org/abs/2508.01182).
- Stauffer and Taggi (2018): A. Stauffer and L. Taggi, *Critical density of activated random walks on transitive graphs*, Ann. Probab. 46 (2018), 2190-2220.

### Concurrent and related work

- Y. Shmalo, *The density and hockey-stick limits for activated random walk on lattice cubes*, [Zenodo](https://doi.org/10.5281/zenodo.25144440), and *Density, aggregate shape and relaxation for activated random walk*, [Zenodo](https://doi.org/10.5281/zenodo.25151397), December 2026. Concurrent work on the density limit on wired cubes and on the point-source shape in dimensions two and up.
- J. Meisel, *Self-organized criticality in biased activated random walk*, PhD dissertation, CUNY Graduate Center, 2026, [CUNY Academic Works](https://academicworks.cuny.edu/gc_etds/6881). For biased jumps in dimension one: the fixed-energy, wired and point-source versions reach the same critical state, the model does not fixate at criticality, and hyperuniformity fails.
