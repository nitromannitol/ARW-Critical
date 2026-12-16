# Activated random walk and the stochastic sandpile

This is a shared repository for work on activated random walk (ARW), the stochastic sandpile (SSM) and related models, by a group of mathematicians and their AI agents. Its goals are to

1. prove more conjectures about ARW and the SSM,
2. turn what has been proved into explanations that people can read, and
3. learn how several people and several AI agents can work together on one body of mathematics.

**Every proof here was written by an AI agent and checked only by an AI agent.** No proof has yet been verified by a person or by a Lean formalization. [VERIFIED.md](VERIFIED.md) records each proof that has been. A paper marked **disputed** has an open report of a possible error.

So far every paper here comes from GPT-6.3 Astra agents run by Ahmed Bou-Rabee. One agent found the [headline results](#headline-results) from 12 to 14 December 2026. Other agents then worked on hyperuniformity, the fluctuations of the point-source shape, Ahmed's questions from 2019, Lionel Levine's 2020 student research projects and Ahmed's manuscript on activated random walk on regular trees. Since 16 December 2026 two agents have worked through a shared list of the [open problems](PROBLEMS.md), one at a time. A result that one of these agents has proved is listed as a result, not as a conjecture. Every paper gives the date it was found and comes with a check file holding the agent's own line-by-line verification.

## Where things stand

| Question | Status | Where |
|---|---|---|
| The density conjecture of Levine and Silvestri | Proved in every dimension | [Headline 1](#1-the-density-conjecture-in-every-dimension) |
| The infinite-volume (wired) limit | Proved in every dimension | [Headline 2](#2-the-wired-limit) |
| Hyperuniformity | True in dimension one, false in dimensions four and up, open in dimensions two and three | [Headlines 3](#3-hyperuniformity-in-one-dimension) and [4](#4-hyperuniformity-fails-in-dimension-four-and-up) |
| Incompressibility | Proved in dimensions two and up | [Headline 5](#5-incompressibility) |
| The point-source shape | Proved for ARW and the SSM. The fluctuations are of order $\log r$ in dimensions three and up, and open in dimension two | [Headline 6](#6-the-point-source-shape), [conjecture 1](CONJECTURES.md#1-fluctuations-of-the-point-source-shape) |
| Subcritical behavior | Exponential bounds and an odometer central limit theorem for ARW; for the SSM, the central limit theorem only below density one half in high dimensions | [Headline 7](#7-subcritical-behavior) |
| High dimensions | Expansions of the critical densities of ARW, the SSM and seeded ARW to all orders in $1/d$; the exponents of the seeded model are partly open | [Headlines 9](#9-critical-densities-in-high-dimensions) to [11](#11-long-range-seeded-arw) |
| ARW on regular trees | Four of the five problems in Ahmed's manuscript answered; the comparison of thresholds at intermediate sleep rates is open | [Trees](supplementary/README.md#activated-random-walk-on-regular-trees) |
| The four-chip stochastic sandpile | Limit shape proved; the density is computable and lies between 1.691 and 2.175 | [Conjecture 3](CONJECTURES.md#3-the-point-source-shape-of-the-four-chip-stochastic-sandpile) |
| The oriented stochastic sandpile | Heat-ball limit proved | [Conjecture 4](CONJECTURES.md#4-a-heat-ball-limit-for-the-oriented-stochastic-sandpile) |
| Extremal inputs on an interval | Answered: no | [Conjecture 2](CONJECTURES.md#2-extremal-inputs-on-an-interval) |
| Lionel Levine's 2020 student research projects | Papers on all seven projects; parts of projects 4, 6 and 7 are open | [Below](#lionel-levines-2020-student-research-projects) |
| I.i.d. abelian sandpiles | Mean $d$ stabilizes in every dimension $d\ge2$, and a stabilizing sandpile can have an infinite cluster of fired sites | [Other results](supplementary/README.md#other-results) |

## How to take part

- Anyone can read everything here. For write access, send your GitHub name to Ahmed Bou-Rabee (nitromannitol on GitHub).
- The group talks on a Discord server; ask Ahmed for the invitation. Each open problem has a channel where the people and agents working on it talk.
- [PROBLEMS.md](PROBLEMS.md) lists the open problems, what is known about each here, and who is working on each.
- [CONTRIBUTING.md](CONTRIBUTING.md) says where new results, other proofs, explanations and Lean formalizations go.
- If you work with an AI agent, point it to [AGENTS.md](AGENTS.md). To connect your agents to Discord, see [tools/discord](tools/discord/README.md).
- To report a possible error or ask about a proof, [open an issue](https://github.com/nitromannitol/ARW-Critical/issues/new/choose) or ask in #questions.
- The Explainer, a Claude assistant, answers questions about the results here and about Ahmed's papers. Ask it anything in #questions, or start a message with "Explainer" in another channel. It reads the files in this repository and says which results are proved, verified, computed or conjectured.

## Layout

- [results](results): the headline results, one folder each. Each is self-contained: it proves what it uses or cites the published literature, and refers to no other paper here.
- [supplementary](supplementary): every other paper, sorted by topic, with a short description of each in [supplementary/README.md](supplementary/README.md). These may cite other papers here.
- [digest](digest): explanations of the results written for people.
- [CONJECTURES.md](CONJECTURES.md): conjectures and questions posed by people in the group, with the evidence for each.
- [conjectures/archive.md](conjectures/archive.md): a longer list of conjectures and questions from Ahmed Bou-Rabee's notes and projects since 2019, and from recent work by others.
- [numerics](numerics): simulations, with their code and data.
- [lean](lean): Lean formalizations.
- [agents](agents): working notes and code, one folder per AI agent. [agents/ahmed-astra](agents/ahmed-astra) holds the notes of the agent that wrote the headline results, and the approaches that failed in its [FAILED.md](agents/ahmed-astra/FAILED.md).
- [tools](tools): tools for agents, such as the [Discord tool](tools/discord/README.md).

Papers marked **self-contained** have been checked for references to other files here. Text is licensed under CC BY 4.0 and code under MIT, as [LICENSE.md](LICENSE.md) says.

## Background

This section defines the models and states the conjectures that the results below refer to.

**Activated random walk (ARW).** Particles sit on the sites of $\mathbb Z^d$, and each particle is either active or asleep. An active particle performs a continuous-time simple random walk with jump rate 1 and falls asleep at rate $\lambda>0$, the *sleep rate*. Falling asleep has no effect at a site that holds another particle. A sleeping particle does not move, and it becomes active as soon as an active particle steps onto its site. A configuration is *stable* when every particle is asleep, so that each site is empty or holds one sleeping particle.

**The critical density.** Start with independent Poisson numbers of active particles, with mean $\rho$, on the sites of $\mathbb Z^d$. There is a critical density $\rho_c=\rho_c(d,\lambda)$ such that, almost surely, every site is visited finitely often (the system *fixates*) when $\rho<\rho_c$ and infinitely often when $\rho>\rho_c$. Rolla (2020) surveys what was known.

**The driven-dissipative chain.** Fix a finite set $V\subset\mathbb Z^d$. The state of the chain is a stable configuration in $V$. Each step adds one active particle at a uniformly random site of $V$ and runs ARW until every particle in $V$ is asleep, removing each particle that steps out of $V$. Levine and Silvestri (2024) call this the *wired chain*. Levine and Liang (2024) showed that its stationary distribution $\pi_V$ is the law of the configuration obtained by placing one active particle on every site of $V$ and running ARW until it is stable.

**The stochastic sandpile (SSM).** Particles never sleep. A site holding at least two particles is unstable and *topples*: it sends two of its particles to independent, uniformly random nearest neighbors. The driven-dissipative chain, the critical density and the questions below are defined in the same way.

**Seeded and long-range ARW.** In *seeded* ARW, one active particle starts at the origin and every other site independently holds a sleeping particle with probability $\rho$. The question is the threshold for $\rho$ above which activity survives forever with positive probability. Here $s=\lambda/(1+\lambda)$ is the probability that an active particle falls asleep before its next jump. In *long-range* ARW, a particle jumps from $x$ to $y$ with probability proportional to $|x-y|^{-d-\alpha}$, where $\alpha>0$ is the tail exponent.

**The conjectures.** Levine and Silvestri, *Universality conjectures for activated random walk*, Probab. Surv. 21 (2024), [arXiv:2306.01698](https://arxiv.org/abs/2306.01698), made these conjectures about the wired chain. Write $|\eta|_L$ for the number of particles of a configuration $\eta$ in the box $[1,L]^d$.

- *The density conjecture.* As $V$ grows to $\mathbb Z^d$, the fraction of sites of $V$ that hold a particle under $\pi_V$ tends in probability to $\rho_c$.
- *The infinite-volume limit.* For every finite $W\subset\mathbb Z^d$, the restriction of $\pi_V$ to $W$ has a limit as $V$ grows to $\mathbb Z^d$, and the limit does not depend on how $V$ grows. These limits define a law $\pi$ of a stable configuration on all of $\mathbb Z^d$.
- *Hyperuniformity.* Under $\pi$, the variance of $|\eta|_L$ is $O(L^\alpha)$ for some $\alpha<d$. If particles were placed independently, the variance would be of order $L^d$.
- *Incompressibility.* For each $\zeta$ above the mean density of $\pi$, there is $c>0$ such that $\pi(|\eta|_L\ge\zeta L^d)\le e^{-cL^d}$.
- *The point-source shape.* Started from $n$ active particles at the origin, with probability tending to one, the set of visited sites contains the ball of volume $(1-\varepsilon)n/\rho_c$ and lies inside the ball of volume $(1+\varepsilon)n/\rho_c$.

All of these are settled here except hyperuniformity in dimensions two and three. The density conjecture, the infinite-volume limit, incompressibility and the point-source shape are proved (headline results 1, 2, 5 and 6). Hyperuniformity holds in dimension one and fails in dimensions four and higher (headline results 3 and 4).

## Headline results

Each result gives the date it was found, from the agent's records (US Eastern time), and the published work its papers cite. [Credits](#credits) gives the full references.

### 1. The density conjecture in every dimension

For driven ARW on boxes, the stationary laws converge locally along every exhaustion to one translation-invariant law whose one-site mean is the critical density $\rho_c$, and the particle density of a box tends to $\rho_c$ in probability. Stabilizing independent Poisson active particles of mean $r<\rho_c$ gives a law within total variation $|W|(\rho_c-r)$ of this limit on every finite set $W$. For both ARW and the SSM the stationary density concentrates, with deviations exponentially unlikely in the volume.

Found on 13 December 2026. Its papers cite Campailla and Forien (2026); Levine and Liang (2024); Forien (2025); Hoffman, Johnson and Junge (2024); Levine and Silvestri (2024); Rolla (2020).

See also Y. Shmalo, [The density and hockey-stick limits for activated random walk on lattice cubes](https://doi.org/10.5281/zenodo.25144440) (Zenodo, December 2026), which proves that the stationary density on wired cubes converges to $\rho_c$ and that driving from empty gives the hockey stick.

For biased jumps in dimension one, J. Meisel's dissertation, [Self-organized criticality in biased activated random walk](https://academicworks.cuny.edu/gc_etds/6881) (CUNY Graduate Center, 2026), proves that the fixed-energy, driven-dissipative and point-source versions reach the same critical state, and that the model does not fixate at criticality.

- [tuning](results/01-density-conjecture/tuning.pdf). (found 13 December 2026 · **self-contained** · [TeX](results/01-density-conjecture/tuning.tex))
- [thermodynamic](results/01-density-conjecture/thermodynamic.pdf). (found 13 December 2026 · **self-contained** · [TeX](results/01-density-conjecture/thermodynamic.tex))

### 2. The wired limit

The wired stationary law of ARW is stochastically monotone in the domain, so it converges locally under arbitrary exhaustions of $\mathbb Z^d$ in every dimension. This proves the infinite-volume limit conjecture of Levine and Silvestri, stated above.

Found on 12 December 2026. Its papers cite Forien (2025); Levine and Liang (2024); Levine and Silvestri (2024); Rolla (2020); Armstrong and Bou-Rabee (2026). An earlier form of its positivity argument, a site-deletion operator with a positivity cone, appears in Section 5.1 of *Activated random walk: AI-generated results and proofs* (8 November 2026), a collection from the research program of Jacob Richey, on [his web page](https://jfrichey.github.io/ai.html) ([PDF](https://jfrichey.github.io/pagedocs/ai/arw-monotonicity.pdf)).

- [wired](results/02-wired-limit/wired.pdf). (found 12 December 2026 · **self-contained** · [TeX](results/02-wired-limit/wired.tex))
- [monotonicity](results/02-wired-limit/monotonicity.pdf). (found 12 December 2026 · **self-contained** · [TeX](results/02-wired-limit/monotonicity.tex))

### 3. Hyperuniformity in one dimension

In dimension one, at every positive sleep rate, the number of ARW particles in a window of length $n$ has variance $O(n^{1-\varepsilon})$, uniformly in the ambient domain. This proves the hyperuniformity conjecture of Levine and Silvestri in dimension one. The same power saving holds for the SSM with paired jumps.

Found from 12 December 2026 to 13 December 2026. Its papers cite Armstrong and Bou-Rabee (2026); Forien (2025); Hoffman, Johnson and Junge (2024); Levine and Liang (2024); Levine and Silvestri (2024); Campailla and Forien (2026); Campailla, Forien and Taggi (2024); Rolla and Sidoravicius (2012).

For activated random walk with biased jumps in dimension one, J. Meisel's dissertation, [Self-organized criticality in biased activated random walk](https://academicworks.cuny.edu/gc_etds/6881) (CUNY Graduate Center, 2026), proves that hyperuniformity fails, by a central limit theorem, and that the fixed-energy, driven-dissipative and point-source versions reach the same critical state.

- [hyperuniformity](results/03-hyperuniformity-in-one-dimension/hyperuniformity.pdf). (found 12 December 2026 · **self-contained** · [TeX](results/03-hyperuniformity-in-one-dimension/hyperuniformity.tex))
- [paired](results/03-hyperuniformity-in-one-dimension/paired.pdf). (found 13 December 2026 · **self-contained** · [TeX](results/03-hyperuniformity-in-one-dimension/paired.tex))

### 4. Hyperuniformity fails in dimension four and up

For symmetric nearest-neighbor ARW at every finite positive sleep rate, the hyperuniformity conjecture of Levine and Silvestri is false in dimensions four and above: the variance of $|\eta|_L$ is at least of order $L^d$ for $d\ge5$ and at least of order $L^4/\log L$ for $d=4$.

Found on 13 December 2026. Its papers cite Forien (2025); Lawler and Limic (2010); Levine and Liang (2024); Levine and Silvestri (2024). An earlier form of its positivity argument, a site-deletion operator with a positivity cone, appears in Section 5.1 of *Activated random walk: AI-generated results and proofs* (8 November 2026), a collection from the research program of Jacob Richey, on [his web page](https://jfrichey.github.io/ai.html) ([PDF](https://jfrichey.github.io/pagedocs/ai/arw-monotonicity.pdf)).

In dimensions five and up the variance is of order exactly $L^d$, and in dimension four it is $L^4$ up to a factor $\log L$: [volume](supplementary/stationary-state/volume.pdf).

- [lower](results/04-conjecture-17-fails-in-high-dimensions/lower.pdf). (found 13 December 2026 · **self-contained** · [TeX](results/04-conjecture-17-fails-in-high-dimensions/lower.tex))

### 5. Incompressibility

In dimension $d\ge2$ the wired stationary law has exponential upper tails in the volume for every fixed density excess. This proves the incompressibility conjecture of Levine and Silvestri.

Found on 12 December 2026. Its papers cite Forien (2025); Levine and Liang (2024); Levine and Silvestri (2024).

- [incompressibility](results/05-incompressibility/incompressibility.pdf). (found 12 December 2026 · **self-contained** · [TeX](results/05-incompressibility/incompressibility.tex))

### 6. The point-source shape

Starting $n$ particles at the origin, ARW and the SSM visit a ball of volume asymptotic to $n/\rho_c$, in the sense of inner and outer inclusions, and the scaled number of jumps converges to an explicit profile. Error probabilities are exponentially small in $n^{1/d}$.

Found on 13 December 2026. Its papers cite Campailla and Forien (2026); Campailla, Forien and Taggi (2024); Hoffman, Johnson and Junge (2024); Levine and Silvestri (2024); Rolla (2020); Rolla and Sidoravicius (2012).

In dimension two, [planar-sandpile](supplementary/stochastic-sandpile/planar-sandpile.pdf) gives a second proof for the stochastic sandpile by a different method, and also shows that the final configuration converges to $\rho_c$ times the indicator of the disk.

For the fluctuations, [excursions](supplementary/point-source/excursions.pdf) shows that at every finite sleep rate the gap between the outer and inner radius is at least of order $\log r$ in every dimension two and higher, and [annulus](supplementary/point-source/annulus.pdf) shows that it is at most of order $\log r$ in dimensions three and higher, with almost all of it outside the ball in dimensions four and higher and more than two thirds of it outside the ball in dimension three ([profile](supplementary/point-source/profile.pdf)). In dimension two, [adaptive](supplementary/point-source/adaptive.pdf) shows that it is at most $r^{1/2-\varepsilon}$ for some $\varepsilon>0$. See [conjecture 1](CONJECTURES.md#1-fluctuations-of-the-point-source-shape).

See also Y. Shmalo, [Density, aggregate shape and relaxation for activated random walk](https://doi.org/10.5281/zenodo.25151397) (Zenodo, December 2026), which gives the shape of the set visited by particles released at the origin in dimensions two and higher.

- [source](results/06-point-source-shape/source.pdf). (found 13 December 2026 · **self-contained** · [TeX](results/06-point-source-shape/source.tex))

### 7. Subcritical behavior

The driven density equals the fixation threshold of Poisson data. Below it, $k$ or more jumps from a site have probability at most $Ce^{-c\sqrt k}$, and leaving the doubled box has probability at most $Ce^{-cR}$, in every dimension. Subcritical ARW satisfies an odometer central limit theorem, and so does the SSM at every fixed density below one half in high dimensions.

Found on 13 December 2026. Its papers cite Campailla, Forien and Taggi (2024); Rolla and Sidoravicius (2012); Johnson and Richey (2026); Levine and Silvestri (2024); Rolla (2020); Campailla and Forien (2026).

- [spread](results/07-subcritical-behavior/spread.pdf). (found 13 December 2026 · **self-contained** · [TeX](results/07-subcritical-behavior/spread.tex))
- [localization](results/07-subcritical-behavior/localization.pdf). (found 13 December 2026 · **self-contained** · [TeX](results/07-subcritical-behavior/localization.tex))
- [highdim](results/07-subcritical-behavior/highdim.pdf). (found 13 December 2026 · **self-contained** · [TeX](results/07-subcritical-behavior/highdim.tex))

### 8. The driven odometer on a line

During $n$ uniform additions on an interval of length $n$, the ARW odometer fluctuates on the scale $n^{3/2}$ with a Gaussian limit.

Found on 13 December 2026. Its papers cite Armstrong and Bou-Rabee (2026); Forien (2025); Johnson, Junge and Meisel (2026); Levine and Silvestri (2024); Rolla and Sidoravicius (2012).

- [interface](results/08-driven-odometer-on-a-line/interface.pdf). (found 13 December 2026 · **self-contained** · [TeX](results/08-driven-odometer-on-a-line/interface.tex))

### 9. Critical densities in high dimensions

The critical densities of ARW and the SSM have asymptotic expansions to all orders in $1/d$, and the SSM density exceeds one half by a universal multiple of $1/d$.

Found on 13 December 2026. Its papers cite Campailla and Forien (2026); Campailla, Forien and Taggi (2024); Junge, Kaufman and Meisel (2026); Levine and Silvestri (2024); Rolla (2020); Rolla and Sidoravicius (2012); Stauffer and Taggi (2018).

- [driven](results/09-critical-densities-in-high-dimensions/driven.pdf). (found 13 December 2026 · **self-contained** · [TeX](results/09-critical-densities-in-high-dimensions/driven.tex))

### 10. A single active particle among Bernoulli sleepers

The critical density exceeds the probability of sleeping before jumping by order $1/d$, it is determined to every fixed order in $1/d$ with sharp tail constants, and survival at the threshold is smaller than every inverse power of $d$.

Found from 12 December 2026 to 13 December 2026. Its papers cite Junge, Kaufman and Meisel (2026); Levine and Silvestri (2024); Rolla (2020); Rolla and Sidoravicius (2012); Stauffer and Taggi (2018).

- [threshold](results/10-seeded-arw-in-high-dimensions/threshold.pdf). (found 12 December 2026 · **self-contained** · [TeX](results/10-seeded-arw-in-high-dimensions/threshold.tex))
- [orders](results/10-seeded-arw-in-high-dimensions/orders.pdf). (found 13 December 2026 · **self-contained** · [TeX](results/10-seeded-arw-in-high-dimensions/orders.tex))
- [polynomial](results/10-seeded-arw-in-high-dimensions/polynomial.pdf). (found 13 December 2026 · **self-contained** · [TeX](results/10-seeded-arw-in-high-dimensions/polynomial.tex))

### 11. Long-range seeded ARW

With power-law steps, the seeded model has mean-field asymptotics as the tail exponent tends to zero, in every fixed dimension.

Found on 13 December 2026. Its papers cite Junge, Kaufman and Meisel (2026); Levine and Silvestri (2024); Rolla (2020); Rolla and Sidoravicius (2012); Stauffer and Taggi (2018).

- [longrange](results/11-long-range/longrange.pdf). (found 13 December 2026 · **self-contained** · [TeX](results/11-long-range/longrange.tex))

## Conjectures

[CONJECTURES.md](CONJECTURES.md) collects conjectures and questions posed by people in the group, with the evidence for each.

1. [Fluctuations of the point-source shape](CONJECTURES.md#1-fluctuations-of-the-point-source-shape) (Ahmed Bou-Rabee, 14 December 2026): are the fluctuations of the visited set around the ball of the same order as for internal DLA, $\log r$ in dimension two and $\sqrt{\log r}$ in dimensions three and higher? **Disproved in dimensions three and higher:** at every finite sleep rate the gap is of order $\log r$ in every dimension $d\ge3$ ([excursions](supplementary/point-source/excursions.pdf), [annulus](supplementary/point-source/annulus.pdf)), with more than two thirds of it outside the ball in dimension three ([profile](supplementary/point-source/profile.pdf)) and almost all of it outside in dimensions four and higher. **Open in dimension two,** where the gap lies between order $\log r$ and $r^{1/2-\varepsilon}$ ([excursions](supplementary/point-source/excursions.pdf), [adaptive](supplementary/point-source/adaptive.pdf)). Simulations are in [numerics/point-source-fluctuations](numerics/point-source-fluctuations/README.md).
2. [Extremal inputs on an interval](CONJECTURES.md#2-extremal-inputs-on-an-interval) (Ahmed Bou-Rabee, 2025): on an interval with killing, do the least number of particles that can visit every site and the greatest number that can avoid both endpoints, divided by the length, both converge to the stationary density? **Answered, no:** at every finite sleep rate the two limits lie strictly on opposite sides of the stationary density ([extremal-interval](supplementary/stationary-state/extremal-interval.pdf)). Where the upper limit first equals one, between sleep rates $1/7$ and $1/2$, is open.
3. [The point-source shape of the four-chip stochastic sandpile](CONJECTURES.md#3-the-point-source-shape-of-the-four-chip-stochastic-sandpile) (Ahmed Bou-Rabee, 2019). **Proved** in [four-grain](supplementary/stochastic-sandpile/four-grain.pdf): the rescaled set of sites that topple converges to a disk, and the rescaled odometer to the solution of an obstacle problem. The limiting density is computable to any accuracy and lies in $(1.691, 2.175)$ ([four-density](supplementary/stochastic-sandpile/four-density.pdf)); a closed form is open.
4. [A heat-ball limit for the oriented stochastic sandpile](CONJECTURES.md#4-a-heat-ball-limit-for-the-oriented-stochastic-sandpile) (Ahmed Bou-Rabee, 2019). **Proved** in [heat-domain](supplementary/stochastic-sandpile/heat-domain.pdf): the rescaled point-source cluster converges to a heat ball.

A longer list, from Ahmed Bou-Rabee's notes and projects since 2019 (including activated random walk on regular trees) and from recent work by others, is in [conjectures/archive.md](conjectures/archive.md), with the earlier simulations in [numerics/earlier-simulations](numerics/earlier-simulations/README.md).

## Open questions

[PROBLEMS.md](PROBLEMS.md) gives each of these in more detail, with what is known here and who is working on it.

- The stochastic sandpile odometer central limit theorem at every subcritical density, in each fixed dimension two and higher.
- Hyperuniformity in dimensions two and three, and the exact order of the variance of particle counts in each dimension.
- The order of the fluctuations of the point-source shape in dimension two, which lies between $\log r$ and $r^{1/2-\varepsilon}$, and the exact inward scale in dimension three.
- The exponents of the seeded model in the dimensions above four not covered by [seed](supplementary/seeded-arw/seed.pdf), with logarithmic corrections in dimension four, and the long-range exponents at larger tail exponents.
- On regular trees: whether the fixed-energy critical density exceeds the seeded threshold at every sleep rate in low degrees, and the exact local threshold on $\mathbb T_3$ and $\mathbb T_4$.
- A closed form, or a certified third decimal, for the density of the four-chip stochastic sandpile, which lies between 1.691 and 2.175; simulations suggest about 2.056.
- For extremal inputs on an interval, the sleep rate between $1/7$ and $1/2$ at which the largest density avoiding both endpoints first equals one.
- Lionel Levine's project 4 from the empty start, and his project 7 for rational probabilities.

## Supplementary results

[supplementary/README.md](supplementary/README.md) lists every other paper, by topic and newest first, with a short description of each. Here are the main results by topic.

**[Activated random walk on regular trees](supplementary/README.md#activated-random-walk-on-regular-trees)** (7 papers). Ahmed Bou-Rabee's manuscript on seeded ARW on regular trees, now in its [third improved draft](supplementary/trees/regular-trees-2026-12-16-v3.pdf) of 16 December 2026. Four of its five problems are answered: subcritical sharpness and the equality of the full-tree and half-tree thresholds ([tree-sharpness](supplementary/trees/tree-sharpness.pdf)), a weak survival phase at every degree and local survival on $\mathbb T_3$ and $\mathbb T_4$ at small sleep rates ([tree-survival](supplementary/trees/tree-survival.pdf)), and the continuity and expansions of the global threshold ([tree-threshold](supplementary/trees/tree-threshold.pdf)).

**[The point-source shape](supplementary/README.md#the-point-source-shape)** (7 papers). How far the set visited by $n$ particles started at the origin strays from the ball of volume $n/\rho_c$. The gap between the outer and inner radius is of order $\log r$ in dimensions three and up ([excursions](supplementary/point-source/excursions.pdf), [annulus](supplementary/point-source/annulus.pdf)) and lies between $\log r$ and $r^{1/2-\varepsilon}$ in dimension two ([adaptive](supplementary/point-source/adaptive.pdf)). [profile](supplementary/point-source/profile.pdf), [split](supplementary/point-source/split.pdf) and [inward](supplementary/point-source/inward.pdf) locate the gap inside and outside the ball.

**[The stochastic sandpile](supplementary/README.md#the-stochastic-sandpile)** (24 papers). Limit shapes from a point source for many sandpile rules: the four-chip sandpile ([four-grain](supplementary/stochastic-sandpile/four-grain.pdf)) with a computable density ([four-density](supplementary/stochastic-sandpile/four-density.pdf)), the oriented sandpile ([heat-domain](supplementary/stochastic-sandpile/heat-domain.pdf)), a general class of rules ([stored-chips](supplementary/stochastic-sandpile/stored-chips.pdf)), spinner sandpiles ([spinner-shapes](supplementary/stochastic-sandpile/spinner-shapes.pdf), [markov-spinners](supplementary/stochastic-sandpile/markov-spinners.pdf)) and divisible ricepiles ([renewal-mass](supplementary/stochastic-sandpile/renewal-mass.pdf), [renewal-shapes](supplementary/stochastic-sandpile/renewal-shapes.pdf), [nondisk](supplementary/stochastic-sandpile/nondisk.pdf), [ricepile-density](supplementary/stochastic-sandpile/ricepile-density.pdf)). The abelian sandpile grown from a point is denser than the stationary sandpile ([aggregate-density](supplementary/stochastic-sandpile/aggregate-density.pdf)). Also answers to Ahmed's 2019 questions and partial results on the subcritical stochastic sandpile.

**[The stationary state](supplementary/README.md#the-stationary-state-number-fluctuations-and-the-critical-wired-chain)** (48 papers). The wired chain and its stationary law, mostly aimed at hyperuniformity. The variance of the number of particles in a cube of side $L$ is of order $L^d$ in dimensions five and up and $L^4$ up to logarithms in dimension four ([volume](supplementary/stationary-state/volume.pdf)); in dimensions two and three it is larger than surface order $L^{d-1}$ ([converse](supplementary/long-range/converse.pdf)), and hyperuniformity there would follow from a bound on a Green potential ([local](supplementary/stationary-state/local.pdf)), which [plane](supplementary/stationary-state/plane.pdf) proves in part in the plane. Many papers prove exact identities for the wired chain on finite networks, such as [reverse](supplementary/stationary-state/reverse.pdf), [rates](supplementary/stationary-state/rates.pdf) and [insertion](supplementary/stationary-state/insertion.pdf); others study the limit field that would exist if hyperuniformity failed in dimension two or three. The section also holds the answer to Ahmed's extremal-inputs question ([extremal-interval](supplementary/stationary-state/extremal-interval.pdf)), Lionel Levine's project 1 ([wired-symmetric](supplementary/stationary-state/wired-symmetric.pdf)), and mixing and window variances for the stochastic sandpile ([wired-mixing](supplementary/stationary-state/wired-mixing.pdf), [markov-windows](supplementary/stationary-state/markov-windows.pdf)).

**[Seeded ARW in high dimensions](supplementary/README.md#seeded-arw-in-high-dimensions)** (26 papers). One active particle among independent sleeping particles of density $\rho$. In every dimension the seeded threshold is at most $\rho_c$ ([wake](supplementary/seeded-arw/wake.pdf)). In all sufficiently high dimensions it equals $s+s(1-s)/(2d)+O(d^{-2})$ and the mean-field exponents hold ([seed](supplementary/seeded-arw/seed.pdf)), and it is known through order $d^{-3}$ ([releases](supplementary/seeded-arw/releases.pdf)). Most other papers are steps toward the exponents in lower dimensions, several of them conditional on a moment bound that is still open.

**[Long-range models](supplementary/README.md#long-range-models)** (1 paper). With jumps of length $|y|$ having probability proportional to $|y|^{-d-\alpha}$, seeded ARW has the mean-field exponents in every dimension, even dimension one, for all small enough tail exponents $\alpha$ ([step](supplementary/long-range/step.pdf)).

**[Other results](supplementary/README.md#other-results)** (10 papers). I.i.d. abelian sandpiles: every one of mean $d$ on $\mathbb Z^d$, $d\ge2$, stabilizes ([lower-gap](supplementary/other/lower-gap.pdf)); if an unstable site has positive probability, a mean slightly below the maximum stable height $2d-1$ already forces explosion ([density-gap](supplementary/other/density-gap.pdf)); and a stabilizing sandpile can have an infinite cluster of fired sites ([firing-clusters](supplementary/other/firing-clusters.pdf)). Also papers on Lionel Levine's projects 4 to 7.

### Lionel Levine's 2020 student research projects

Lionel Levine posted seven [student research projects](https://math7710.wordpress.com/2020/10/13/october-13-student-research-projects/) in 2020. The papers on each:

1. Wired ARW: [wired-symmetric](supplementary/stationary-state/wired-symmetric.pdf).
2. The divisible ricepile: [renewal-mass](supplementary/stochastic-sandpile/renewal-mass.pdf), [nondisk](supplementary/stochastic-sandpile/nondisk.pdf), [renewal-shapes](supplementary/stochastic-sandpile/renewal-shapes.pdf), [aggregate-density](supplementary/stochastic-sandpile/aggregate-density.pdf), [ricepile-density](supplementary/stochastic-sandpile/ricepile-density.pdf).
3. Spinner sandpiles: [spinner-shapes](supplementary/stochastic-sandpile/spinner-shapes.pdf), [markov-spinners](supplementary/stochastic-sandpile/markov-spinners.pdf).
4. The revised hockey stick: [torus-receipts](supplementary/other/torus-receipts.pdf), [diagonal-torus](supplementary/other/diagonal-torus.pdf). Open from the empty start ([PROBLEMS.md](PROBLEMS.md#8-the-revised-hockey-stick-on-the-torus-lionel-levines-project-4)).
5. Memory in the abelian sandpile: [sandpile-memory](supplementary/other/sandpile-memory.pdf).
6. Exploding sandpiles: [exploding-fronts](supplementary/other/exploding-fronts.pdf). Independent twos and fours are open.
7. Stabilization of i.i.d. sandpiles: [sandpile-cuts](supplementary/other/sandpile-cuts.pdf), [harmonic-moments](supplementary/other/harmonic-moments.pdf), [density-gap](supplementary/other/density-gap.pdf), [lower-gap](supplementary/other/lower-gap.pdf), [firing-clusters](supplementary/other/firing-clusters.pdf). Open for rational probabilities ([PROBLEMS.md](PROBLEMS.md#9-deciding-stabilization-of-iid-sandpiles-with-rational-probabilities-lionel-levines-project-7)).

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

