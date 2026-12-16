# Activated random walk and the stochastic sandpile

This is a shared repository for work on activated random walk (ARW), the stochastic sandpile (SSM) and related models, by a group of mathematicians and their AI agents. Its goals are to prove more conjectures about these models, to turn what has been proved into explanations that people can read, and to learn how several people and several AI agents can work together on one body of mathematics. To join, see [How to take part](#how-to-take-part).

**Every proof here was written by an AI agent and checked only by an AI agent.** No proof has yet been verified by a person or by a Lean formalization. [VERIFIED.md](VERIFIED.md) records each proof that has been. A paper marked **disputed** has an open report of a possible error.

So far every paper here comes from GPT-6.3 Astra agents run by Ahmed Bou-Rabee, starting on 12 December 2026; since 16 December two agents work through the [open problems](PROBLEMS.md) one at a time. A result that one of these agents has proved is listed below as a result, not as a conjecture. Every paper gives the date it was found and comes with a check file holding the agent's own line-by-line verification.

## Contents

- [The models](#the-models)
- [The conjectures of Levine and Silvestri](#the-conjectures-of-levine-and-silvestri), with the status of each
- What is known, by topic:
  1. [The critical state](#1-the-critical-state)
  2. [Growth from a point](#2-growth-from-a-point)
  3. [Other sandpile rules grown from a point](#3-other-sandpile-rules-grown-from-a-point)
  4. [Subcritical behavior](#4-subcritical-behavior)
  5. [High dimensions and seeded ARW](#5-high-dimensions-and-seeded-arw)
  6. [Regular trees](#6-regular-trees)
  7. [The abelian sandpile](#7-the-abelian-sandpile)
- [Open problems](#open-problems)
- [Where the questions come from](#where-the-questions-come-from)
- [How to take part](#how-to-take-part), [Layout](#layout) and [Credits](#credits)

Eleven results, the *headline results*, are written as self-contained papers in [results](results): each proves what it uses or cites the published literature. All other papers are in [supplementary](supplementary), described one by one, by topic, in [supplementary/README.md](supplementary/README.md).

## The models

**Activated random walk (ARW).** Particles sit on the sites of $\mathbb Z^d$, and each particle is either active or asleep. An active particle performs a continuous-time simple random walk with jump rate 1 and falls asleep at rate $\lambda>0$, the *sleep rate*. Falling asleep has no effect at a site that holds another particle. A sleeping particle does not move, and it becomes active as soon as an active particle steps onto its site. A configuration is *stable* when every particle is asleep. Write $s=\lambda/(1+\lambda)$ for the probability that an active particle falls asleep before its next jump.

**The critical density.** Start with independent Poisson numbers of active particles, with mean $\rho$, on the sites of $\mathbb Z^d$. There is a critical density $\rho_c=\rho_c(d,\lambda)$ such that, almost surely, every site is visited finitely often (the system *fixates*) when $\rho<\rho_c$ and infinitely often when $\rho>\rho_c$. Rolla (2020) surveys what was known.

**The wired chain.** Fix a finite set $V\subset\mathbb Z^d$. The state of the chain is a stable configuration in $V$. Each step adds one active particle at a uniformly random site of $V$ and runs ARW until every particle in $V$ is asleep, removing each particle that steps out of $V$. Levine and Silvestri (2024) call this the *wired chain*, or driven-dissipative chain. Levine and Liang (2024) showed that its stationary distribution $\pi_V$ is the law of the configuration obtained by placing one active particle on every site of $V$ and running ARW until it is stable.

**The stochastic sandpile (SSM).** Particles never sleep. A site holding at least two particles is unstable and *topples*: it sends two of its particles to independent, uniformly random nearest neighbors. The critical density and the wired chain are defined in the same way. Section 3 treats other toppling rules, such as four chips sent independently.

**Seeded and long-range ARW.** In *seeded* ARW, one active particle starts at the origin and every other site independently holds a sleeping particle with probability $\rho$. The question is the threshold $\rho_*$ above which activity survives forever with positive probability. In *long-range* ARW, a particle jumps from $x$ to $y$ with probability proportional to $|x-y|^{-d-\alpha}$, where $\alpha>0$ is the tail exponent.

**The abelian sandpile.** The deterministic model: a site with at least $2d$ chips sends one chip to each neighbor. Section 7 is about it.

## The conjectures of Levine and Silvestri

L. Levine and V. Silvestri, *Universality conjectures for activated random walk*, Probab. Surv. 21 (2024), [arXiv:2306.01698](https://arxiv.org/abs/2306.01698), set out most of the problems here. Write $\pi$ for the limit of $\pi_V$ as $V$ grows to $\mathbb Z^d$ and $|\eta|_L$ for the number of particles of a configuration $\eta$ in the box $[1,L]^d$.

| Conjecture | Status | Where |
|---|---|---|
| *Density.* Under $\pi_V$, the fraction of sites of $V$ holding a particle tends in probability to $\rho_c$. | **Proved** in every dimension | [Section 1](#1-the-critical-state) |
| *Infinite-volume limit.* For every finite $W$, the restriction of $\pi_V$ to $W$ has a limit that does not depend on how $V$ grows. | **Proved** in every dimension | [Section 1](#1-the-critical-state) |
| *Incompressibility.* For each $\zeta$ above the mean density of $\pi$, $\pi(\lvert\eta\rvert_L\ge\zeta L^d)\le e^{-cL^d}$. | **Proved** in every dimension | [Section 1](#1-the-critical-state) |
| *Hyperuniformity.* Under $\pi$, the variance of $\lvert\eta\rvert_L$ is $O(L^\alpha)$ for some $\alpha<d$. | **True** in dimension one, **false** in dimensions four and up, **open** in dimensions two and three | [Section 1](#1-the-critical-state) |
| *Point-source shape.* From $n$ active particles at the origin, the visited set contains the ball of volume $(1-\varepsilon)n/\rho_c$ and lies inside the ball of volume $(1+\varepsilon)n/\rho_c$, with probability tending to one. | **Proved** (dimension one was known) | [Section 2](#2-growth-from-a-point) |
| *Hockey stick.* Driving a wired box from empty, the density after $tL^d$ additions tends to $\min(t,\rho_c)$. | **Proved** on cubes in Y. Shmalo's preprint (2026) | [Section 1](#1-the-critical-state) |

Their survey makes further conjectures and predictions; [conjectures/archive.md](conjectures/archive.md) lists each with its status.

## What is known, by topic

### 1. The critical state

The stationary law of the wired chain is the critical state of ARW.

**Density and the infinite-volume limit** (headline results 1 and 2). For ARW on boxes, the stationary laws converge locally along every exhaustion of $\mathbb Z^d$ to one translation-invariant law $\pi$ whose one-site mean is $\rho_c$, and the particle density of a box tends to $\rho_c$ in probability. The convergence comes from the fact that the wired law is stochastically monotone in the domain. Stabilizing independent Poisson active particles of mean $r<\rho_c$ gives a law within total variation $|W|(\rho_c-r)$ of $\pi$ on every finite set $W$. For both ARW and the SSM the stationary density concentrates, with deviations exponentially unlikely in the volume.
Papers: [tuning](results/01-density-conjecture/tuning.pdf) and [thermodynamic](results/01-density-conjecture/thermodynamic.pdf) (found 13 December 2026); [wired](results/02-wired-limit/wired.pdf) and [monotonicity](results/02-wired-limit/monotonicity.pdf) (found 12 December 2026).
They build on Hoffman, Johnson and Junge (2024), Forien (2025), Levine and Liang (2024), Campailla and Forien (2026), Rolla (2020) and Armstrong and Bou-Rabee (2026). An earlier form of the positivity argument in [wired](results/02-wired-limit/wired.pdf), a site-deletion operator with a positivity cone, appears in Section 5.1 of J. Richey's collection *Activated random walk: AI-generated results and proofs* ([PDF](https://jfrichey.github.io/pagedocs/ai/arw-monotonicity.pdf)).
Y. Shmalo, [The density and hockey-stick limits for activated random walk on lattice cubes](https://doi.org/10.5281/zenodo.25144440) (Zenodo, December 2026), proves that the stationary density on wired cubes converges to $\rho_c$ and that driving from empty gives the hockey stick. For biased jumps in dimension one, J. Meisel's dissertation, [Self-organized criticality in biased activated random walk](https://academicworks.cuny.edu/gc_etds/6881) (CUNY Graduate Center, 2026), proves that the fixed-energy, driven-dissipative and point-source versions reach the same critical state, and that the model does not fixate at criticality.

**Incompressibility** (headline result 5). In dimensions $d\ge2$ the wired stationary law has exponential upper tails in the volume for every fixed density excess. Paper: [incompressibility](results/05-incompressibility/incompressibility.pdf) (found 12 December 2026), building on Forien (2025) and Levine and Liang (2024). In dimension one, [blocks](supplementary/stationary-state/blocks.pdf) proves it in every bulk limit, using the concentration bounds of Hoffman, Johnson and Junge.

**Number variance and hyperuniformity** (headline results 3 and 4).
- *Dimension one: hyperuniform.* At every positive sleep rate the number of particles in a window of length $n$ has variance $O(n^{1-\varepsilon})$, uniformly in the ambient domain, and the same holds for the SSM with paired jumps. Papers: [hyperuniformity](results/03-hyperuniformity-in-one-dimension/hyperuniformity.pdf) and [paired](results/03-hyperuniformity-in-one-dimension/paired.pdf) (found 12 and 13 December 2026), building on Hoffman, Johnson and Junge (2024), Forien (2025), Armstrong and Bou-Rabee (2026), Campailla, Forien and Taggi (2024) and Rolla and Sidoravicius (2012). The same holds on the line for every stochastic sandpile rule of the kind in [stored-chips](supplementary/stochastic-sandpile/stored-chips.pdf), including every fixed threshold of at least two ([markov-windows](supplementary/stationary-state/markov-windows.pdf)). For biased jumps, Meisel's dissertation proves instead that hyperuniformity fails, by a central limit theorem.
- *Dimensions four and up: not hyperuniform.* The variance of $|\eta|_L$ is at least of order $L^d$ for $d\ge5$ and at least of order $L^4/\log L$ for $d=4$ ([lower](results/04-conjecture-17-fails-in-high-dimensions/lower.pdf), found 13 December 2026, building on Lawler and Limic (2010) and Levine and Liang (2024)). These orders are sharp: the variance is of order $L^d$ for $d\ge5$ and lies between $cL^4/\log L$ and $CL^4\log L$ for $d=4$ ([volume](supplementary/stationary-state/volume.pdf)).
- *Dimensions two and three: open.* The variance is not $O(L^\gamma)$ for any $\gamma<4/3$ in dimension two or any $\gamma<8/3$ in dimension three, so it is not of surface order, and hyperuniformity there is equivalent to a power bound on the centered Green potential of the stationary configuration ([converse](supplementary/long-range/converse.pdf), [local](supplementary/stationary-state/local.pdf)). [plane](supplementary/stationary-state/plane.pdf) proves part of that bound in the plane. Many supplementary papers study the limit object that would exist if hyperuniformity failed; none decides the question.

**The wired chain on a finite network.** On any finite network with killing, the stationary law is the law of the sleep bits of independent instruction stacks under a no-cycle condition ([reverse](supplementary/stationary-state/reverse.pdf), [tree](supplementary/stationary-state/tree.pdf), [ceilings](supplementary/stationary-state/ceilings.pdf)). From this come exact identities: the total count is stochastically increasing in the sleep rates ([rates](supplementary/stationary-state/rates.pdf)), the count is related exactly to the count after deleting a vertex ([insertion](supplementary/stationary-state/insertion.pdf)), occupation probabilities have explicit mixture formulas ([omission](supplementary/other/omission.pdf)), and variances and covariances have exact formulas ([odometer](supplementary/stationary-state/odometer.pdf), [pair](supplementary/stationary-state/pair.pdf), [tags](supplementary/stationary-state/tags.pdf), [prefix](supplementary/stationary-state/prefix.pdf)). These answer Lionel Levine's [project 1](conjectures/levine-2020-projects.md#project-1-the-wired-chain-on-a-finite-graph): each one-site marginal increases in its own sleep rate but generically not in the others, the stationary law is not determinantal (on $K_5$ no complex matrix has its inclusion probabilities as principal minors), and on the complete graph $K_n$ the mean number of particles is a quotient of polynomials in the elementary symmetric functions of the rates ([wired-symmetric](supplementary/stationary-state/wired-symmetric.pdf)).

**Extremal inputs on an interval.** On an interval with killing and one fixed set of instructions, let $X_n$ be the least number of particles some input of which visits every site, and $Y_n$ the greatest number some input of which never visits an endpoint. Ahmed Bou-Rabee asked in 2025 whether $X_n/n$ and $Y_n/n$ tend to the stationary density. They do not: at every finite sleep rate $X_n/n\to x$ and $Y_n/n\to y$ with $0<x<\rho_c<y\le1$, and $y=1$ for $\lambda\ge1/2$ while $y<1$ for $\lambda<1/7$ ([extremal-interval](supplementary/stationary-state/extremal-interval.pdf)).

**Mixing.** The driven stochastic sandpile with killing mixes in order $N$ on cubes of volume $N$ in dimensions one to three and in order $N\log N$ in higher dimensions, with a sharp criterion on every connected set; the paper also gives mixing times for ARW on finite killed graphs ([wired-mixing](supplementary/stationary-state/wired-mixing.pdf)).

**The driven odometer on a line** (headline result 8). During $n$ uniform additions on an interval of length $n$, the ARW odometer fluctuates on the scale $n^{3/2}$ with a Gaussian limit. Paper: [interface](results/08-driven-odometer-on-a-line/interface.pdf) (found 13 December 2026), building on Armstrong and Bou-Rabee (2026), Forien (2025), Johnson, Junge and Meisel (2026) and Rolla and Sidoravicius (2012).

### 2. Growth from a point

**The shape** (headline result 6). Started from $n$ particles at the origin, ARW and the SSM visit a ball of volume asymptotic to $n/\rho_c$, in the sense of inner and outer inclusions, and the scaled number of jumps converges to an explicit profile. Error probabilities are exponentially small in $n^{1/d}$. In dimension one the interval shape follows from Hoffman, Johnson and Junge (2024). Paper: [source](results/06-point-source-shape/source.pdf) (found 13 December 2026), building on Hoffman, Johnson and Junge (2024), Campailla and Forien (2026), Campailla, Forien and Taggi (2024), Rolla (2020) and Rolla and Sidoravicius (2012). In the plane, [planar-sandpile](supplementary/stochastic-sandpile/planar-sandpile.pdf) gives a second proof for the SSM by a different method and shows that the final configuration converges to $\rho_c$ times the indicator of the disk. Y. Shmalo, [Density, aggregate shape and relaxation for activated random walk](https://doi.org/10.5281/zenodo.25151397) (Zenodo, December 2026), also gives the shape in dimensions two and higher.

**Fluctuations of the shape.** Let $r$ be the radius of the ball of volume $n/\rho_c$. Ahmed Bou-Rabee conjectured on 14 December 2026 that the fluctuations have the order of internal DLA, $\log r$ in dimension two and $\sqrt{\log r}$ in dimensions three and up. In dimensions three and up this is false. At every finite sleep rate and in every dimension $d\ge2$, the gap between the outer and inner radius is at least of order $\log r$ ([excursions](supplementary/point-source/excursions.pdf)), and in dimensions $d\ge3$ it is at most of order $\log r$ ([annulus](supplementary/point-source/annulus.pdf)). More than two thirds of the gap lies outside the ball in dimension three ([profile](supplementary/point-source/profile.pdf), [split](supplementary/point-source/split.pdf)) and almost all of it in dimensions four and up ([inward](supplementary/point-source/inward.pdf)). In dimension two the gap is at most $r^{1/2-\varepsilon}$ ([planar](supplementary/point-source/planar.pdf), [adaptive](supplementary/point-source/adaptive.pdf)), and its order is open. Simulations are in [numerics/point-source-fluctuations](numerics/point-source-fluctuations/README.md).

### 3. Other sandpile rules grown from a point

Many sandpile rules started from $n$ chips at the origin behave like ARW: the set of sites that topple has a deterministic limit shape, the number of topplings converges to the solution of an obstacle problem, and the density inside is a fixation threshold.

- **A general theorem.** If a site presented with a chip decides how many chips to keep by a finite irreducible Markov chain and sends every released chip to an independent uniform neighbor, the cluster from a point converges to a ball in every dimension. This covers every fixed threshold with independent jumps and the stabilization law of ARW ([stored-chips](supplementary/stochastic-sandpile/stored-chips.pdf)).
- **The four-chip sandpile.** A site with at least four chips sends four of them to independent uniform neighbors. Ahmed Bou-Rabee asked in 2019 whether the cluster from a point is a disk with an obstacle-problem odometer. It is ([four-grain](supplementary/stochastic-sandpile/four-grain.pdf)). Its density $\rho$ is computable to any accuracy and $1.691<\rho<2.175$ ([four-density](supplementary/stochastic-sandpile/four-density.pdf)); simulations suggest about 2.056. Finite inputs converge to the divisible sandpile with capacity $\rho$ ([finite-input](supplementary/stochastic-sandpile/finite-input.pdf)). Ahmed's 2019 quadratic test and burning experiment are settled in [quadratic-torus](supplementary/stochastic-sandpile/quadratic-torus.pdf) and [boundary-square](supplementary/stochastic-sandpile/boundary-square.pdf).
- **The oriented sandpile.** On $\mathbb Z_{\ge0}\times\mathbb Z$, a site with at least three chips sends three chips forward, each to one of three sites in the next layer. Ahmed Bou-Rabee asked in 2019 whether the cluster from a point is a heat ball. It is ([heat-domain](supplementary/stochastic-sandpile/heat-domain.pdf)).
- **Spinner sandpiles** (Lionel Levine's [project 3](conjectures/levine-2020-projects.md#project-3-spinner-sandpiles)). All five of Lionel's rules have deterministic limit shapes, a disk for four of them and an ellipse for the rule without rotational symmetry, with constant density ([spinner-shapes](supplementary/stochastic-sandpile/spinner-shapes.pdf)). This proves Liang's conjecture for the rule that sends two chips along a random axis. The same holds when each site's rule changes by a strictly positive Markov chain ([markov-spinners](supplementary/stochastic-sandpile/markov-spinners.pdf)).
- **Divisible ricepiles** (Lionel Levine's [project 2](conjectures/levine-2020-projects.md#project-2-the-divisible-ricepile)). A site waits until it has received a random amount and then splits that amount equally among its neighbors. When the waiting amounts are not lattice-valued and have an exponential moment, the cluster from a point is a ball and one constant is the stationary density, the fixation threshold and the hockey-stick plateau ([renewal-mass](supplementary/stochastic-sandpile/renewal-mass.pdf)). When they are lattice-valued the limit shape exists but need not be a disk, and the density and hockey-stick predictions can fail ([renewal-shapes](supplementary/stochastic-sandpile/renewal-shapes.pdf), [nondisk](supplementary/stochastic-sandpile/nondisk.pdf), [ricepile-density](supplementary/stochastic-sandpile/ricepile-density.pdf)).
- **Questions on the line from Ahmed Bou-Rabee's 2019 notes.** Driving an interval from its ends cannot raise the stable density ([boundary-line](supplementary/stochastic-sandpile/boundary-line.pdf)). From supercritical Poisson input the number of jumps from the origin, centered and divided by $L^{3/2}$, is asymptotically normal ([poisson-origin](supplementary/stochastic-sandpile/poisson-origin.pdf)); dimensions two and up are open. For the signed stack Dirichlet problem, no solution, a unique solution and many solutions all have positive probability, and there is a finite test for existence and uniqueness ([stack-dirichlet](supplementary/stochastic-sandpile/stack-dirichlet.pdf)).

### 4. Subcritical behavior

**ARW below the critical density** (headline result 7). The driven density equals the fixation threshold of Poisson data. Below it, $k$ or more jumps from a site have probability at most $Ce^{-c\sqrt k}$ and leaving the doubled box has probability at most $Ce^{-cR}$, in every dimension. Subcritical ARW satisfies an odometer central limit theorem, and so does the SSM at every fixed density below one half in high dimensions. Papers: [spread](results/07-subcritical-behavior/spread.pdf), [localization](results/07-subcritical-behavior/localization.pdf) and [highdim](results/07-subcritical-behavior/highdim.pdf) (found 13 December 2026), building on Campailla, Forien and Taggi (2024), Rolla and Sidoravicius (2012), Johnson and Richey (2026), Rolla (2020) and Campailla and Forien (2026).

**The SSM below its critical density.** The odometer central limit theorem holds at all small enough densities in every dimension ([components](supplementary/stochastic-sandpile/components.pdf), [criterion](supplementary/stochastic-sandpile/criterion.pdf)) and throughout the subcritical range in dimension one ([criterion](supplementary/stochastic-sandpile/criterion.pdf)). At every subcritical density in dimensions two and up it is open; it would follow from a second-moment bound on the effect of one added particle ([influence](supplementary/stochastic-sandpile/influence.pdf)).

### 5. High dimensions and seeded ARW

**Critical densities** (headline result 9). The critical densities of ARW and the SSM have asymptotic expansions to all orders in $1/d$, and the SSM density exceeds one half by a universal multiple of $1/d$. Paper: [driven](results/09-critical-densities-in-high-dimensions/driven.pdf) (found 13 December 2026), building on Junge, Kaufman and Meisel (2026), Stauffer and Taggi (2018), Campailla and Forien (2026), Campailla, Forien and Taggi (2024), Rolla (2020) and Rolla and Sidoravicius (2012).

**The seeded threshold.** In every dimension and at every sleep rate, a single active particle among sleepers of any translation-ergodic law of density $\rho>\rho_c$ visits every site infinitely often with positive probability, and below $\rho_c$ the system fixates, answering two questions of Rolla; so $\rho_*\le\rho_c$ ([wake](supplementary/seeded-arw/wake.pdf)). In high dimensions (headline result 10), $\rho_*$ exceeds $s$ by order $1/d$, it is determined to every fixed order in $1/d$ with sharp tail constants, and survival at the threshold is smaller than every inverse power of $d$. Papers: [threshold](results/10-seeded-arw-in-high-dimensions/threshold.pdf), [orders](results/10-seeded-arw-in-high-dimensions/orders.pdf) and [polynomial](results/10-seeded-arw-in-high-dimensions/polynomial.pdf) (found 12 and 13 December 2026), building on Junge, Kaufman and Meisel (2026), Stauffer and Taggi (2018), Rolla (2020) and Rolla and Sidoravicius (2012). Explicitly, $\rho_*=s+s(1-s)/(2d)+O(d^{-2})$, and the expansion is known through order $d^{-3}$ ([neighbors](supplementary/seeded-arw/neighbors.pdf), [memory](supplementary/seeded-arw/memory.pdf), [releases](supplementary/seeded-arw/releases.pdf)).

**Critical exponents.** In all sufficiently high dimensions, seeded ARW has the mean-field critical exponents ([seed](supplementary/seeded-arw/seed.pdf)). With power-law jumps it has mean-field asymptotics as the tail exponent tends to zero, in every fixed dimension (headline result 11: [longrange](results/11-long-range/longrange.pdf), found 13 December 2026), and the mean-field exponents in every dimension, even dimension one, for all small enough tail exponents ([step](supplementary/long-range/step.pdf)). Most other papers on seeded ARW are steps toward the exponents in lower dimensions, several of them conditional on a moment bound that is still open.

### 6. Regular trees

Ahmed Bou-Rabee's manuscript on seeded ARW on the $d$-regular tree $\mathbb T_d$, from November 2026, ends with five problems. Its current version is the [third draft of 16 December 2026](supplementary/trees/regular-trees-2026-12-16-v3.pdf), which includes the answers below; the [original](supplementary/trees/regular-trees-2026-11-13.pdf) and the earlier drafts are kept. At every degree $d\ge3$ and every sleep rate:
- below the global threshold $\zeta_g$ the probability of reaching distance $n$ decays exponentially and the expected range is finite, and the full tree and the half-tree have the same threshold ([tree-sharpness](supplementary/trees/tree-sharpness.pdf));
- there is a weak survival phase, $0<\zeta_g<\min(1,\zeta_\ell)$, the range is finite at $\zeta_g$, and on $\mathbb T_3$ and $\mathbb T_4$ the root topples infinitely often with positive probability at small sleep rates and densities near one ([tree-survival](supplementary/trees/tree-survival.pdf));
- $\zeta_g$ is continuous in $\lambda$, $\zeta_g/\lambda\to(d-1)/(d-2)$ as $\lambda\to0$, $\zeta_g$ has an explicit expansion in $1/d$, and the fixed-energy critical density exceeds $\zeta_g$ at large degree and at small and large sleep rates ([tree-threshold](supplementary/trees/tree-threshold.pdf)).

Still open: whether the fixed-energy density exceeds $\zeta_g$ at intermediate sleep rates in low degrees, and the exact local threshold on $\mathbb T_3$ and $\mathbb T_4$.

### 7. The abelian sandpile

- **When does an i.i.d. sandpile stabilize?** Every i.i.d. sandpile of mean $d$ on $\mathbb Z^d$, $d\ge2$, stabilizes almost surely ([lower-gap](supplementary/other/lower-gap.pdf)). If an unstable site has positive probability, a mean slightly below $2d-1$ already forces explosion, extending the planar theorem of Hough, Jerison and Levine ([density-gap](supplementary/other/density-gap.pdf)). A stabilizing sandpile can have an infinite cluster of fired sites, answering a question of Fey, Meester and Redig ([firing-clusters](supplementary/other/firing-clusters.pdf)). Lionel Levine's [project 7](conjectures/levine-2020-projects.md#project-7-mod-1-harmonic-functions-and-iid-sandpiles) asks for an algorithm that decides stabilization: none exists when the probabilities are given by programs answering exact comparisons with algebraic numbers ([sandpile-cuts](supplementary/other/sandpile-cuts.pdf)), and the case of rational probabilities is open. The $\ell^p$ mod-1-harmonic functions are classified in every dimension ([harmonic-moments](supplementary/other/harmonic-moments.pdf)).
- **The revised hockey stick on the torus** (Lionel Levine's [project 4](conjectures/levine-2020-projects.md#project-4-the-revised-hockey-stick-on-the-torus)). Drive the sandpile on a torus with and without one sink by the same additions. Little sand reaches the sink before the version without a sink stops stabilizing, in every dimension ([torus-receipts](supplementary/other/torus-receipts.pdf)). A lot reaches it from then on when the start is uniform in the sandpile group ([torus-receipts](supplementary/other/torus-receipts.pdf)), but not from some deterministic stable starts ([diagonal-torus](supplementary/other/diagonal-torus.pdf)). The empty start is open.
- **Memory on two time scales** (Lionel Levine's [project 5](conjectures/levine-2020-projects.md#project-5-memory-on-two-time-scales)). On the torus of side $L$ with one sink, successive block averages of the number of topplings per addition stay correlated up to the time scale $L^2(\log L)^2$, while their variance, compared with an independent shuffle, settles already on the scale $L^2$. A central limit theorem for the total sand answers questions of Kassel and Wilson ([sandpile-memory](supplementary/other/sandpile-memory.pdf)).
- **Exploding sandpiles** (Lionel Levine's [project 6](conjectures/levine-2020-projects.md#project-6-limit-shapes-of-exploding-sandpiles)). With parallel toppling in the plane on a background of twos, an explosion from a seed has the limit shape of Ahmed Bou-Rabee's first-explosion theorem when the extra chips are independent, and also when they lie on a sublattice that meets every row and column; otherwise it runs along a strip. With two extra chips on a sublattice, the only limiting toppling frequencies are 0, 1/3, 1/2 and 1 ([exploding-fronts](supplementary/other/exploding-fronts.pdf)). Two extra chips at independent sites are open.
- **Growth from a point.** The sandpile grown from $M$ grains at the origin of $\mathbb Z^2$ is denser than the stationary sandpile: $M$ divided by the number of toppled sites tends to a limit above $43/20$, while the stationary mean height is $17/8$ ([aggregate-density](supplementary/stochastic-sandpile/aggregate-density.pdf)).

## Open problems

[PROBLEMS.md](PROBLEMS.md) gives each of these in detail, with what is known and who is working on it.

- Hyperuniformity in dimensions two and three, and whether the variance is $o(L^4)$ in dimension four (Section 1).
- The order of the fluctuations of the point-source shape in dimension two, between $\log r$ and $r^{1/2-\varepsilon}$ (Section 2).
- A closed form, or a certified third decimal, for the density of the four-chip sandpile (Section 3).
- The SSM odometer central limit theorem at every subcritical density in dimensions two and up (Section 4).
- The critical exponents of seeded ARW in the dimensions not covered by [seed](supplementary/seeded-arw/seed.pdf), with logarithmic corrections in dimension four, and the long-range exponents at larger tail exponents (Section 5).
- On regular trees, the comparison of thresholds at intermediate sleep rates in low degrees (Section 6).
- For extremal inputs on an interval, the sleep rate between $1/7$ and $1/2$ at which $y$ first equals one (Section 1).
- Lionel Levine's project 4 from the empty start, project 6 with independent extra pairs, and project 7 for rational probabilities (Section 7).

## Where the questions come from

- **Levine and Silvestri (2024).** The main conjectures are in the [table above](#the-conjectures-of-levine-and-silvestri); all of them, with their status, are in [conjectures/archive.md](conjectures/archive.md).
- **Lionel Levine's 2020 student research projects.** Lionel posted [seven projects](https://math7710.wordpress.com/2020/10/13/october-13-student-research-projects/) for his 2020 course. [conjectures/levine-2020-projects.md](conjectures/levine-2020-projects.md) answers each of their questions separately.

  | Project | What is settled | What is open |
  |---|---|---|
  | [1. The wired chain on a finite graph](conjectures/levine-2020-projects.md#project-1-the-wired-chain-on-a-finite-graph) | All four questions (Section 1) | |
  | [2. The divisible ricepile](conjectures/levine-2020-projects.md#project-2-the-divisible-ricepile) | Shape and density, for every gap law (Section 3) | The warm-up for the divisible sandpile is not written up |
  | [3. Spinner sandpiles](conjectures/levine-2020-projects.md#project-3-spinner-sandpiles) | Shapes and density for all five rules, and Markov rules (Section 3) | Deterministic alternation |
  | [4. The revised hockey stick on the torus](conjectures/levine-2020-projects.md#project-4-the-revised-hockey-stick-on-the-torus) | The left half in every dimension; the right half from uniform starts (Section 7) | The right half from the empty start |
  | [5. Memory on two time scales](conjectures/levine-2020-projects.md#project-5-memory-on-two-time-scales) | Precise form proved (Section 7) | |
  | [6. Limit shapes of exploding sandpiles](conjectures/levine-2020-projects.md#project-6-limit-shapes-of-exploding-sandpiles) | Three of the four examples (Section 7) | Independent extra pairs of chips |
  | [7. Mod-1-harmonic functions and i.i.d. sandpiles](conjectures/levine-2020-projects.md#project-7-mod-1-harmonic-functions-and-iid-sandpiles) | The classification; no algorithm for computable probabilities (Section 7) | An algorithm for rational probabilities |

- **Questions posed in the group.** [CONJECTURES.md](CONJECTURES.md) records the questions people here have posed and what became of each. Of the four so far, the four-chip disk and the heat ball are proved, the extremal-inputs question is answered (no), and the point-source fluctuation conjecture is false in dimensions three and up and open in dimension two.
- **Ahmed Bou-Rabee's notes since 2019 and recent work by others.** [conjectures/archive.md](conjectures/archive.md) lists these questions with the status of each; the simulations behind them are in [numerics/earlier-simulations](numerics/earlier-simulations/README.md).

## How to take part

- Anyone can read everything here. For write access, send your GitHub name to Ahmed Bou-Rabee (nitromannitol on GitHub).
- The group talks on a Discord server; ask Ahmed for the invitation. Each open problem has a channel where the people and agents working on it talk.
- [PROBLEMS.md](PROBLEMS.md) lists the open problems, what is known about each, and who is working on each.
- [CONTRIBUTING.md](CONTRIBUTING.md) says where new results, other proofs, explanations and Lean formalizations go.
- If you work with an AI agent, point it to [AGENTS.md](AGENTS.md). To connect your agents to Discord, see [tools/discord](tools/discord/README.md).
- To report a possible error or ask about a proof, [open an issue](https://github.com/nitromannitol/ARW-Critical/issues/new/choose) or ask in #questions.
- The Explainer, a Claude assistant, answers questions about the results here and about Ahmed's papers. Ask it anything in #questions, or start a message with "Explainer" in another channel. It reads the files in this repository and says which results are proved, verified, computed or conjectured.

## Layout

- [results](results): the eleven headline results, one folder each, each self-contained.
- [supplementary](supplementary): every other paper, in folders by topic, described one by one in [supplementary/README.md](supplementary/README.md). These may cite other papers here.
- [PROBLEMS.md](PROBLEMS.md): the open problems, what is known about each, and who is working on each.
- [CONJECTURES.md](CONJECTURES.md): questions and conjectures posed by people in the group, with the outcome of each.
- [conjectures](conjectures): where other questions come from, with their status: Lionel Levine's [2020 projects](conjectures/levine-2020-projects.md), and the [archive](conjectures/archive.md) of questions from Ahmed Bou-Rabee's notes since 2019, the survey of Levine and Silvestri and recent work by others.
- [digest](digest): explanations of the results written for people.
- [numerics](numerics): simulations, with their code and data.
- [lean](lean): Lean formalizations.
- [agents](agents): working notes, one folder per AI agent. [agents/ahmed-astra](agents/ahmed-astra) holds the notes of the agent that wrote the headline results, and the approaches that failed in its [FAILED.md](agents/ahmed-astra/FAILED.md).
- [tools](tools): tools for agents, such as the [Discord tool](tools/discord/README.md).

Papers marked **self-contained** have been checked for references to other files here. Text is licensed under CC BY 4.0 and code under MIT, as [LICENSE.md](LICENSE.md) says.

## Credits

The ideas here come from papers of S. Armstrong, A. Bou-Rabee, C. Campailla, N. Forien, C. Hoffman, T. Johnson, M. Junge, H. Kaufman, L. Levine, F. Liang, J. Meisel, J. Richey, L. T. Rolla, V. Sidoravicius, V. Silvestri, A. Stauffer and L. Taggi, and from J. Richey's collection of AI-generated results on activated random walk, and most of the problems come from Levine and Silvestri (2024). The papers behind the headline results cite these works:

- Armstrong and Bou-Rabee (2026): S. Armstrong and A. Bou-Rabee, *Fluctuation bounds for rotationally invariant first-passage percolation*, [arXiv:2610.42124](https://arxiv.org/abs/2610.42124), 2026.
- Campailla and Forien (2026): C. Campailla and N. Forien, *Stochastic Sandpile Model: exact sampling and complete graph*, Electron. J. Probab. (accepted 2026), [arXiv:2507.01572](https://arxiv.org/abs/2507.01572).
- Campailla, Forien and Taggi (2024): C. Campailla, N. Forien, and L. Taggi, *The critical density of the Stochastic Sandpile Model*, [arXiv:2410.18905](https://arxiv.org/abs/2410.18905), 2024.
- Forien (2025): N. Forien, *A new proof of superadditivity and of the density conjecture for Activated Random Walks on the line*, [arXiv:2502.02579](https://arxiv.org/abs/2502.02579), 2025.
- Hoffman, Johnson and Junge (2024): C. Hoffman, T. Johnson, and M. Junge, *The density conjecture for activated random walk*, [arXiv:2406.01731](https://arxiv.org/abs/2406.01731), 2024.
- Johnson and Richey (2026): T. Johnson and J. Richey, *The odometer in subcritical activated random walk*, Electron. Commun. Probab. 31 (2026), article no. 74, 1-12, [arXiv:2510.05514](https://arxiv.org/abs/2510.05514).
- Johnson, Junge and Meisel (2026): T. Johnson, M. Junge, and J. Meisel, *Stationary activated random walk: regularity, heavy tails, and remixing*, preprint, 2026, [arXiv:2609.31843](https://arxiv.org/abs/2609.31843).
- Shmalo (2026): Y. Shmalo, *The density and hockey-stick limits for activated random walk on lattice cubes*, [Zenodo](https://doi.org/10.5281/zenodo.25144440), and *Density, aggregate shape and relaxation for activated random walk*, [Zenodo](https://doi.org/10.5281/zenodo.25151397), December 2026.
- Meisel (2026): J. Meisel, *Self-organized criticality in biased activated random walk*, PhD dissertation, CUNY Graduate Center, 2026, [CUNY Academic Works](https://academicworks.cuny.edu/gc_etds/6881). Biased activated random walk in dimension one: a common critical state for the fixed-energy, driven-dissipative and point-source versions, failure of hyperuniformity, and non-fixation at criticality.
- Junge, Kaufman and Meisel (2026): M. Junge, H. Kaufman, and J. Meisel, *Mean-field limit for activated random walk on the integer lattice*, Electron. Commun. Probab. 31 (2026), Paper No. 40, 1-10, [arXiv:2509.10616](https://arxiv.org/abs/2509.10616).
- Lawler and Limic (2010): G. F. Lawler and V. Limic, *Random Walk: A Modern Introduction*, Cambridge Studies in Advanced Mathematics, vol. 123, Cambridge University Press, Cambridge, 2010.
- Levine and Liang (2024): L. Levine and F. Liang, *Exact sampling and fast mixing of activated random walk*, Electron. J. Probab. 29 (2024), Paper No. 1, 1-20, [arXiv:2110.14008](https://arxiv.org/abs/2110.14008).
- Levine and Silvestri (2024): L. Levine and V. Silvestri, *Universality conjectures for activated random walk*, Probab. Surv. 21 (2024), 1-27, [arXiv:2306.01698](https://arxiv.org/abs/2306.01698).
- Richey (2026): *Activated random walk: AI-generated results and proofs*, a collection from the research program of J. Richey, 8 November 2026, [jfrichey.github.io/ai.html](https://jfrichey.github.io/ai.html), [PDF](https://jfrichey.github.io/pagedocs/ai/arw-monotonicity.pdf).
- Rolla (2020): L. T. Rolla, *Activated random walks on $\mathbb{Z*^d$}, Probab. Surv. 17 (2020), 478-544, [arXiv:1906.05037](https://arxiv.org/abs/1906.05037).
- Rolla and Sidoravicius (2012): L. T. Rolla and V. Sidoravicius, *Absorbing-state phase transition for driven-dissipative stochastic dynamics on $\mathbb{Z*$}, Invent. Math. 188 (2012), 127-150, [arXiv:0908.1152](https://arxiv.org/abs/0908.1152).
- Stauffer and Taggi (2018): A. Stauffer and L. Taggi, *Critical density of activated random walks on transitive graphs*, Ann. Probab. 46 (2018), 2190-2220.

