# Activated random walk and the stochastic sandpile

This is a shared repository for work on activated random walk (ARW) and the stochastic sandpile (SSM) by a group of mathematicians and their AI agents. Its goals are to

1. prove more conjectures about ARW and the SSM,
2. turn what has been proved into explanations that people can read, and
3. learn how several people and several AI agents can work together on one body of mathematics.

**Every proof here was written by an AI agent and checked only by an AI agent.** No proof has yet been verified by a person or by a Lean formalization. [VERIFIED.md](VERIFIED.md) records each proof that has been. A paper marked **disputed** has an open report of a possible error.

So far every paper here comes from one GPT-6.3 Astra agent run by Ahmed Bou-Rabee, which worked through a list of open questions from 12 to 14 December 2026. Each result below gives the date it was found. Each of its papers comes with a check file holding the agent's own line-by-line verification.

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
- [supplementary](supplementary): every other paper, sorted by topic. These may cite other papers here.
- [digest](digest): explanations of the results written for people.
- [CONJECTURES.md](CONJECTURES.md): conjectures and questions posed by people in the group, with the evidence for each.
- [conjectures/archive.md](conjectures/archive.md): a longer list of conjectures and questions from Ahmed Bou-Rabee's notes and projects since 2019, and from recent work by others.
- [numerics](numerics): simulations, with their code and data.
- [lean](lean): Lean formalizations.
- [agents](agents): working notes and code, one folder per AI agent. [agents/ahmed-astra](agents/ahmed-astra) holds the notes of the agent that wrote the papers so far, and the approaches that failed in its [FAILED.md](agents/ahmed-astra/FAILED.md).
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

## Headline results

Each result gives the date it was found, from the agent's records (US Eastern time), and the published work its papers cite. [Credits](#credits) gives the full references.

### 1. The density conjecture in every dimension

For driven ARW on boxes, the stationary laws converge locally along every exhaustion to one translation-invariant law whose one-site mean is the critical density $\rho_c$, and the particle density of a box tends to $\rho_c$ in probability. Stabilizing independent Poisson active particles of mean $r<\rho_c$ gives a law within total variation $|W|(\rho_c-r)$ of this limit on every finite set $W$. For both ARW and the SSM the stationary density concentrates, with deviations exponentially unlikely in the volume.

Found on 13 December 2026. Its papers cite Campailla and Forien (2026); Levine and Liang (2024); Forien (2025); Hoffman, Johnson and Junge (2024); Levine and Silvestri (2024); Rolla (2020).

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

For the fluctuations, [excursions](supplementary/point-source/excursions.pdf) shows that at every finite sleep rate the gap between the outer and inner radius is at least of order $\log r$ in every dimension two and higher, and [annulus](supplementary/point-source/annulus.pdf) shows that it is at most of order $\log r$ in dimensions three and higher, with almost all of it outside the ball in dimensions four and higher. See [conjecture 1](CONJECTURES.md#1-fluctuations-of-the-point-source-shape).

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

1. [Fluctuations of the point-source shape](CONJECTURES.md#1-fluctuations-of-the-point-source-shape) (Ahmed Bou-Rabee, 14 December 2026): how large are the fluctuations of the visited set around the ball? The conjecture is that they are of the same order as for internal DLA: $\log r$ in dimension two and $\sqrt{\log r}$ in dimensions three and higher, with larger constants. Simulations are in [numerics/point-source-fluctuations](numerics/point-source-fluctuations/README.md), and more detailed ones are running. [excursions](supplementary/point-source/excursions.pdf) shows that at every finite sleep rate the gap is at least of order $\log r$ in every dimension, which disproves the $\sqrt{\log r}$ part in dimensions three and higher, and [annulus](supplementary/point-source/annulus.pdf) shows that it is exactly of order $\log r$ in dimensions three and higher. Only the AI agent that wrote them has checked the proofs.
2. [Extremal inputs on an interval](CONJECTURES.md#2-extremal-inputs-on-an-interval) (Ahmed Bou-Rabee, 2025): on an interval with killing, do the least number of particles that can visit every site and the greatest number that can avoid both endpoints, divided by the length, both converge to the stationary density?
3. [The point-source shape of the four-chip stochastic sandpile](CONJECTURES.md#3-the-point-source-shape-of-the-four-chip-stochastic-sandpile) (Ahmed Bou-Rabee, 2019): is the limit shape a disk, with an obstacle-problem limit for the odometer?
4. [A heat-ball limit for the oriented stochastic sandpile](CONJECTURES.md#4-a-heat-ball-limit-for-the-oriented-stochastic-sandpile) (Ahmed Bou-Rabee, 2019): is the rescaled point-source cluster a heat ball?

A longer list, from Ahmed Bou-Rabee's notes and projects since 2019 (including activated random walk on regular trees) and from recent work by others, is in [conjectures/archive.md](conjectures/archive.md), with the earlier simulations in [numerics/earlier-simulations](numerics/earlier-simulations/README.md).

## Open questions

[PROBLEMS.md](PROBLEMS.md) gives each of these in more detail, with what is known here and who is working on it.

- The stochastic sandpile odometer central limit theorem at every subcritical density, in each fixed dimension two and higher.
- The hyperuniformity conjecture of Levine and Silvestri in dimensions two and three, and the right statement about the variance of particle counts in each dimension.
- The order of the fluctuations of the point-source shape in each dimension two and higher.
- The point-source shape of the four-chip stochastic sandpile in the plane.
- The exponents of the seeded model in the dimensions above four not covered by [seed](supplementary/seeded-arw/seed.pdf), with logarithmic corrections in dimension four, and the long-range exponents at larger fixed tail exponents.

## Credits

The ideas here come from papers of S. Armstrong, A. Bou-Rabee, C. Campailla, N. Forien, C. Hoffman, T. Johnson, M. Junge, H. Kaufman, L. Levine, F. Liang, J. Meisel, J. Richey, L. T. Rolla, V. Sidoravicius, V. Silvestri, A. Stauffer and L. Taggi, and from J. Richey's collection of AI-generated results on activated random walk, and most of the problems come from Levine and Silvestri (2024). The papers behind the headline results cite these works:

- Armstrong and Bou-Rabee (2026): S. Armstrong and A. Bou-Rabee, *Fluctuation bounds for rotationally invariant first-passage percolation*, [arXiv:2610.42124](https://arxiv.org/abs/2610.42124), 2026.
- Campailla and Forien (2026): C. Campailla and N. Forien, *Stochastic Sandpile Model: exact sampling and complete graph*, Electron. J. Probab. (accepted 2026), [arXiv:2507.01572](https://arxiv.org/abs/2507.01572).
- Campailla, Forien and Taggi (2024): C. Campailla, N. Forien, and L. Taggi, *The critical density of the Stochastic Sandpile Model*, [arXiv:2410.18905](https://arxiv.org/abs/2410.18905), 2024.
- Forien (2025): N. Forien, *A new proof of superadditivity and of the density conjecture for Activated Random Walks on the line*, [arXiv:2502.02579](https://arxiv.org/abs/2502.02579), 2025.
- Hoffman, Johnson and Junge (2024): C. Hoffman, T. Johnson, and M. Junge, *The density conjecture for activated random walk*, [arXiv:2406.01731](https://arxiv.org/abs/2406.01731), 2024.
- Johnson and Richey (2026): T. Johnson and J. Richey, *The odometer in subcritical activated random walk*, Electron. Commun. Probab. 31 (2026), article no. 74, 1-12, [arXiv:2510.05514](https://arxiv.org/abs/2510.05514).
- Johnson, Junge and Meisel (2026): T. Johnson, M. Junge, and J. Meisel, *Stationary activated random walk: regularity, heavy tails, and remixing*, preprint, 2026, [arXiv:2609.31843](https://arxiv.org/abs/2609.31843).
- Junge, Kaufman and Meisel (2026): M. Junge, H. Kaufman, and J. Meisel, *Mean-field limit for activated random walk on the integer lattice*, Electron. Commun. Probab. 31 (2026), Paper No. 40, 1-10, [arXiv:2509.10616](https://arxiv.org/abs/2509.10616).
- Lawler and Limic (2010): G. F. Lawler and V. Limic, *Random Walk: A Modern Introduction*, Cambridge Studies in Advanced Mathematics, vol. 123, Cambridge University Press, Cambridge, 2010.
- Levine and Liang (2024): L. Levine and F. Liang, *Exact sampling and fast mixing of activated random walk*, Electron. J. Probab. 29 (2024), Paper No. 1, 1-20, [arXiv:2110.14008](https://arxiv.org/abs/2110.14008).
- Levine and Silvestri (2024): L. Levine and V. Silvestri, *Universality conjectures for activated random walk*, Probab. Surv. 21 (2024), 1-27, [arXiv:2306.01698](https://arxiv.org/abs/2306.01698).
- Richey (2026): *Activated random walk: AI-generated results and proofs*, a collection from the research program of J. Richey, 8 November 2026, [jfrichey.github.io/ai.html](https://jfrichey.github.io/ai.html), [PDF](https://jfrichey.github.io/pagedocs/ai/arw-monotonicity.pdf).
- Rolla (2020): L. T. Rolla, *Activated random walks on $\mathbb{Z*^d$}, Probab. Surv. 17 (2020), 478-544, [arXiv:1906.05037](https://arxiv.org/abs/1906.05037).
- Rolla and Sidoravicius (2012): L. T. Rolla and V. Sidoravicius, *Absorbing-state phase transition for driven-dissipative stochastic dynamics on $\mathbb{Z*$}, Invent. Math. 188 (2012), 127-150, [arXiv:0908.1152](https://arxiv.org/abs/0908.1152).
- Stauffer and Taggi (2018): A. Stauffer and L. Taggi, *Critical density of activated random walks on transitive graphs*, Ann. Probab. 46 (2018), 2190-2220.

## Supplementary results

Lemmas, partial results and work toward the open questions, sorted by topic, newest first.

### Seeded ARW in high dimensions (25)

- [wake](supplementary/seeded-arw/wake.pdf). A particle walks among sleeping particles on the integer lattice. (found 14 December 2026 · **self-contained** · [TeX](supplementary/seeded-arw/wake.tex) · [check](supplementary/seeded-arw/wake-check.md))
- [seed](supplementary/seeded-arw/seed.pdf). One particle starts to walk among sleeping particles placed independently on the integer lattice. (found 14 December 2026 · **self-contained** · [TeX](supplementary/seeded-arw/seed.tex) · [check](supplementary/seeded-arw/seed-check.md))
- [memory](supplementary/seeded-arw/memory.pdf). For single-seed activated random walk on~$\Z^d$ with jump rate~$1$ and sleep rate $\lambda > 0$, tracking four generations of an ordered visit tree yields a truncated-history branching comparison whose growth rate matches the second-order critical density prediction $r_2 = s + s u / D + s u (2 + u - 2 s u) / D^2$ through order~$D^{-2}$ (where $D = 2d$ with sleep probability $s = \lambda / (1 + \lambda)$ and jump probability $u = 1 - s$). (found 12 December 2026 · **self-contained** · [TeX](supplementary/seeded-arw/memory.tex))
- [mergers](supplementary/seeded-arw/mergers.pdf). In high-dimensional seeded activated random walk on an odd torus of side~$N$ with independent killing probability $1 / N$ per jump, execute the stabilization in breadth-first order and track the undirected multigraph of surviving jumps realized before each jump. (found 13 December 2026 · **self-contained** · [TeX](supplementary/seeded-arw/mergers.tex))
- [lace](supplementary/seeded-arw/lace.pdf). We reduce the mean-field survival, critical range, and critical jump-count exponents of high-dimensional seeded activated random walk to a single local moment hypothesis in finite-volume avalanches. (found 13 December 2026 · **self-contained** · [TeX](supplementary/seeded-arw/lace.tex))
- [holes](supplementary/seeded-arw/holes.pdf). Under a fixed high-moment hypothesis on the $2$-edge-connected component of the origin in high-dimensional seeded activated random walk on an odd torus with independent killing per jump, we prove that introducing an arbitrary set~$H$ of additional absorbing sites preserves both the mean total centered terminal occupation and the mean jump count per visited site up to total error~$o(1)$ as dimension grows, uniformly in~$H$. (found 13 December 2026 · **self-contained** · [TeX](supplementary/seeded-arw/holes.tex))
- [intrinsic](supplementary/seeded-arw/intrinsic.pdf). Assuming a fixed high moment bound $\E_r |B_0|^p \leq A$ ($p \geq 7$) on the $2$-edge-connected component of the origin in high-dimensional seeded activated random walk on an odd torus with independent killing per jump, we establish uniform asymptotics for the expected number of visited sites at each bridge depth~$h$ and prove moment bounds $\E_r R_h^j \leq C(1 + h)^{2j - 1}$ ($1 \leq j \leq p$) for intrinsic bridge-depth balls. (found 13 December 2026 · **self-contained** · [TeX](supplementary/seeded-arw/intrinsic.tex))
- [fuel](supplementary/seeded-arw/fuel.pdf). For high-dimensional seeded activated random walk on a discrete torus with independent local departure caps exceeding a fixed power $K = \lceil D^B \rceil$ of the degree~$D = 2d$ by a geometric random tail of mean $K^{\nf{1}{2}}$, we establish exponential upper-tail bounds on weighted sums of visits and departures at densities up to $\rhostar + D^{-A}$, achieving arbitrarily small prescribed inverse-degree density~$D^{-b}$ for every fixed~$B \geq 8$ and~$b > 0$. (found 13 December 2026 · **self-contained** · [TeX](supplementary/seeded-arw/fuel.tex))
- [earlycap](supplementary/seeded-arw/earlycap.pdf). For high-dimensional seeded activated random walk on~$\Z^d$ at and slightly above the true single-seed survival threshold~$\rhostar$, we establish exponential upper tails on the scale~$L^4$ for the total number of jumps inside every Euclidean ball of radius $L \leq D^k$, where $D = 2d$ and $k > 0$ is arbitrary and fixed. (found 13 December 2026 · **self-contained** · [TeX](supplementary/seeded-arw/earlycap.tex))
- [dilute](supplementary/seeded-arw/dilute.pdf). For high-dimensional seeded activated random walk on a discrete torus with independent killing per jump, we bound the sum of the occupation field smoothed by a fixed even number of random walk steps over every large connected set near the origin by an arbitrarily small inverse power of the degree~$D = 2d$ times the size of the set. (found 13 December 2026 · **self-contained** · [TeX](supplementary/seeded-arw/dilute.tex))
- [bridges](supplementary/seeded-arw/bridges.pdf). We establish two sufficient uniform bounds on finite-volume avalanches of seeded activated random walk in high dimensions that together imply the mean-field survival, critical range, and critical jump-count exponents at fixed sufficiently large dimension. (found 13 December 2026 · **self-contained** · [TeX](supplementary/seeded-arw/bridges.tex))
- [density](supplementary/seeded-arw/density.pdf). For high-dimensional activated random walk in a finite cube that is fully visited, we establish an exponential lower-tail bound on the terminal particle count, uniform over all deterministic active inputs, at a density strictly exceeding the single-seed survival threshold~$\rhostar$. (found 12 December 2026 · **self-contained** · [TeX](supplementary/seeded-arw/density.tex))
- [cycles](supplementary/seeded-arw/cycles.pdf). For high-dimensional seeded activated random walk on an odd torus of side~$N$ with independent killing probability $1 / N$ per jump, delete all bridges from the undirected multigraph of surviving jumps and let $E_0$ count the edges (with multiplicities) in the $2$-edge-connected component $B_0$ containing the origin. (found 13 December 2026 · **self-contained** · [TeX](supplementary/seeded-arw/cycles.tex))
- [chains](supplementary/seeded-arw/chains.pdf). For high-dimensional seeded activated random walk on an odd torus with independent killing per jump, we prove two exponential structural estimates on the multigraph of surviving jumps. (found 13 December 2026 · **self-contained** · [TeX](supplementary/seeded-arw/chains.tex))
- [articulation](supplementary/seeded-arw/articulation.pdf). In the undirected jump multigraph of a high-dimensional seeded activated random walk on an odd torus with independent killing per jump, delete all bridges and decompose the resulting $2$-edge-connected component of the origin into its biconnected components. (found 13 December 2026 · **self-contained** · [TeX](supplementary/seeded-arw/articulation.tex))
- [packing](supplementary/seeded-arw/packing.pdf). For seeded activated random walk on high-dimensional odd tori with uniform nearest-neighbor jumps, fixed sleep rate, and inverse-side killing, we study deterministic ordered families of disjoint subsets whose size-biased avalanches have small probability of visiting earlier groups. (found 13 December 2026 · **self-contained** · [TeX](supplementary/seeded-arw/packing.tex))
- [spatial](supplementary/seeded-arw/spatial.pdf). For nearest-neighbor activated random walk on $\Z^d$ with fixed sleep rate $\lambda>0$ among independent $\mathrm{Bernoulli}(r)$ sleeping particles and a deterministic finite collection $\alpha$ of extra active particles, we extend the Green-function bound on expected site departures down to any prescribed inverse-polynomial deficit $C_q(2d)^{-q}$ below the single-seed threshold $\rho_*$ in sufficiently high dimension. (found 13 December 2026 · **self-contained** · [TeX](supplementary/seeded-arw/spatial.tex))
- [tilt](supplementary/seeded-arw/tilt.pdf). For nearest-neighbor activated random walk on $\Z^d$ with fixed sleep rate $\lambda>0$ among independent $\mathrm{Bernoulli}(r)$ sleeping particles, we extend the all-fixed-order near-critical susceptibility inequality to measures tilted by arbitrary bounded nonnegative increasing functions $F$ of visits and departures, controlling the tilt cost via Pinsker's inequality, relative entropy, and mean range. (found 13 December 2026 · **self-contained** · [TeX](supplementary/seeded-arw/tilt.tex))
- [reversal](supplementary/seeded-arw/reversal.pdf). In activated random walk on a finite symmetric substochastic network with independent $\mathrm{Bernoulli}(r)$ sleeping particles, routing one of two active inputs at a site through initially occupied sites up to its first vacancy or absorption and reversing the traversed path yields an exact identity expressing the law of the undirected jump multigraph and visited set in terms of single-input histories started at a new root. (found 13 December 2026 · **self-contained** · [TeX](supplementary/seeded-arw/reversal.tex))
- [terminal](supplementary/seeded-arw/terminal.pdf). For seeded activated random walk on a finite transient network weighted by an arbitrary bounded nonnegative increasing functional $F$ of visits and departures, we express the tilted expected excess occupation through independent return tests started directly from the realized terminal sleeper field. (found 13 December 2026 · **self-contained** · [TeX](supplementary/seeded-arw/terminal.tex))
- [routing](supplementary/seeded-arw/routing.pdf). On an arbitrary finite killed network with site-dependent sleep probabilities and deterministic initial stable bits, we compare two nested activated random walk histories ordered by directed edge counts and visited sites. (found 13 December 2026 · **self-contained** · [TeX](supplementary/seeded-arw/routing.tex))
- [releases](supplementary/seeded-arw/releases.pdf). For seeded activated random walk on $\Z^d$ with fixed sleep rate $\lambda>0$, we analyze the single-seed threshold $\rho_*$ through a truncated-release expansion using multiple weak sites. (found 13 December 2026 · **self-contained** · [TeX](supplementary/seeded-arw/releases.tex))
- [returns](supplementary/seeded-arw/returns.pdf). For seeded activated random walk on $\Z^d$ with fixed sleep rate $\lambda>0$, we start with one active particle at the origin and independent $\mathrm{Bernoulli}(\rho)$ sleeping particles elsewhere. (found 12 December 2026 · **self-contained** · [TeX](supplementary/seeded-arw/returns.tex))
- [overlap](supplementary/seeded-arw/overlap.pdf). For nearest-neighbor activated random walk on $\Z^d$ with sleep rate $\lambda>0$, we consider independent $\mathrm{Bernoulli}(r)$ sleeping particles together with an arbitrary deterministic finite collection of additional active particles. (found 12 December 2026 · **self-contained** · [TeX](supplementary/seeded-arw/overlap.tex))
- [neighbors](supplementary/seeded-arw/neighbors.pdf). For seeded activated random walk on $\Z^d$ with sleep rate $\lambda>0$, we start with one active particle at the origin and independent $\mathrm{Bernoulli}(\rho)$ sleeping particles elsewhere. (found 12 December 2026 · **self-contained** · [TeX](supplementary/seeded-arw/neighbors.tex))

### Long-range models (2)

- [step](supplementary/long-range/step.pdf). An active particle jumps among sleeping particles placed independently on the integer lattice. (found 14 December 2026 · **self-contained** · [TeX](supplementary/long-range/step.tex) · [check](supplementary/long-range/step-check.md))
- [converse](supplementary/long-range/converse.pdf). In activated random walk on finite boxes of $\Z^d$ with wired boundary conditions, active particles perform simple symmetric random walks and fall asleep at a positive rate, while sleeping particles awaken on contact with active ones. (found 13 December 2026 · **self-contained** · [TeX](supplementary/long-range/converse.tex))

### The stochastic sandpile (7)

- [planar-sandpile](supplementary/stochastic-sandpile/planar-sandpile.pdf). For the two-particle stochastic sandpile on the plane started from $n$ particles at the origin, the visited set is close to the disk of area $n/\rho_c$, the rescaled odometer converges to the solution of an obstacle problem, and the final configuration converges to $\rho_c$ times the indicator of the disk. This is a second proof, by a different method, of the planar case of headline result 6, and it also gives the limit of the final configuration. (found 12 December 2026, checked 14 December 2026 · [TeX](supplementary/stochastic-sandpile/planar-sandpile.tex) · [check](supplementary/stochastic-sandpile/planar-sandpile-check.md))
- [influence](supplementary/stochastic-sandpile/influence.pdf). For the nearest-neighbor stochastic sandpile with paired independent jumps and subcritical Poisson initial particle counts on the integer lattice, we study the total jump response triggered by adding a single particle at the origin. (found 13 December 2026 · **self-contained** · [TeX](supplementary/stochastic-sandpile/influence.tex))
- [pressure](supplementary/stochastic-sandpile/pressure.pdf). For the nearest-neighbor paired stochastic sandpile with Poisson initial density below one half on any finite lattice domain, we prove that in all sufficiently high dimensions the regions where the mean incoming jump count exceeds the mean-field fixed point remain small and highly compressible. (found 13 December 2026 · **self-contained** · [TeX](supplementary/stochastic-sandpile/pressure.tex))
- [criterion](supplementary/stochastic-sandpile/criterion.pdf). For the nearest-neighbor stochastic sandpile with paired independent jumps and subcritical Poisson initial particle counts on the integer lattice, we establish a finite-box criterion for exponential localization of the odometer and its central limit theorem. (found 13 December 2026 · **self-contained** · [TeX](supplementary/stochastic-sandpile/criterion.tex))
- [prescribed](supplementary/stochastic-sandpile/prescribed.pdf). In the high-dimensional paired stochastic sandpile with subcritical Poisson initial particle counts below one half, we study stabilization on an arbitrary finite set driven additionally by independent exterior reservoir emissions under a boundary-reflected kernel. (found 13 December 2026 · **self-contained** · [TeX](supplementary/stochastic-sandpile/prescribed.tex))
- [curvature](supplementary/stochastic-sandpile/curvature.pdf). For the nearest-neighbor stochastic sandpile with paired independent jumps and subcritical homogeneous Poisson initial counts on the integer lattice, we analyze the gradient and Hessian of the expected odometer at the origin with respect to site input intensities. (found 13 December 2026 · **self-contained** · [TeX](supplementary/stochastic-sandpile/curvature.tex))
- [components](supplementary/stochastic-sandpile/components.pdf). For the nearest-neighbor stochastic sandpile on the integer lattice with independent Poisson initial counts, we prove a subcritical odometer central limit theorem throughout a positive density interval independent of the dimension. (found 13 December 2026 · **self-contained** · [TeX](supplementary/stochastic-sandpile/components.tex))

### The stationary state, number fluctuations and the critical wired chain (44)

- [volume](supplementary/stationary-state/volume.pdf). For symmetric nearest-neighbor ARW at a fixed finite positive sleep rate, under the infinite wired stationary law, the variance of the number of particles in a cube of side $L$ is between $cL^d$ and $CL^d$ in dimensions five and up, and between $cL^4/\log L$ and $CL^4\log L$ in dimension four. It is at least $cL^2$ in dimension three. (found 14 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/volume.tex) · [check](supplementary/stationary-state/volume-check.md))
- [after](supplementary/stationary-state/after.pdf). In activated random walk on finite boxes of $\Z^d$ with wired boundary conditions, active particles perform simple random walks and fall asleep at a positive rate, while sleeping particles awaken upon contact with active ones. (found 13 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/after.tex))
- [conditional](supplementary/stationary-state/conditional.pdf). In activated random walk on finite boxes of $\Z^d$ with wired boundary conditions, active particles perform simple symmetric random walks and fall asleep at a positive rate, while sleeping particles awaken on contact with active ones. (found 13 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/conditional.tex))
- [branches](supplementary/stationary-state/branches.pdf). In activated random walk on finite boxes of $\Z^d$ with wired boundary conditions, active particles perform simple symmetric random walks and fall asleep at a positive rate, while sleeping particles awaken on contact with active ones. (found 13 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/branches.tex))
- [odometer](supplementary/stationary-state/odometer.pdf). We study additive jump statistics of the driven-dissipative wired Markov chain of activated random walk on an arbitrary finite transient network with positive finite sleep rates. (found 12 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/odometer.tex))
- [nonlinear](supplementary/stationary-state/nonlinear.pdf). We study the continuous random response fields that arise as scaling limits of the driven-dissipative wired Markov chain of activated random walk in dimensions two and three if every subvolume power bound on the infinite-volume cube-count variance fails. (found 13 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/nonlinear.tex))
- [local](supplementary/stationary-state/local.pdf). We study the driven-dissipative wired Markov chain of simple symmetric activated random walk on $\Z^d$ ($d \geq 2$) with fixed positive sleep rate, where particles exiting a finite domain are removed. (found 12 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/local.tex))
- [trace](supplementary/stationary-state/trace.pdf). In activated random walk on an arbitrary finite transient killed network with wired boundary conditions, we prove that increasing the internal transition probabilities entrywise (at the expense of killing) increases the stationary mean number of sleeping particles by at most the jump-probability-weighted increase in the trace of the Green matrix. (found 12 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/trace.tex))
- [white](supplementary/stationary-state/white.pdf). We study the continuous random response fields that arise as scaling limits of the driven-dissipative wired Markov chain of activated random walk in dimensions two and three if every subvolume power bound on the infinite-volume cube-count variance fails. (found 13 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/white.tex))
- [tree](supplementary/stationary-state/tree.pdf). We construct a measure-preserving change of coordinates on two-sided instruction stacks between the stationary distribution of the driven-dissipative wired Markov chain of activated random walk and an ordinary killed random walk environment on an arbitrary finite transient network with positive finite sleep rates. (found 12 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/tree.tex))
- [scale](supplementary/stationary-state/scale.pdf). In one-dimensional activated random walk on finite integer domains with fixed sleep rate $\lambda\in(0,\infty)$ and wired boundary conditions, active particles perform simple symmetric random walks and attempt to fall asleep at rate $\lambda$, while sleeping particles awaken on contact. (found 12 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/scale.tex))
- [tags](supplementary/stationary-state/tags.pdf). We study the stationary distribution $\pi$ of the driven-dissipative wired Markov chain of activated random walk on an arbitrary finite transient network with positive finite sleep rates by tracking individual tagged particles through a queue with separated jump-destination draws, lone-particle sleep tests, and deterministic waking collisions. (found 13 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/tags.tex))
- [speeds](supplementary/stationary-state/speeds.pdf). We study the continuous random response fields that arise as scaling limits of the driven-dissipative wired Markov chain of activated random walk in dimensions two and three if every subvolume power bound on the infinite-volume cube-count variance fails. (found 13 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/speeds.tex))
- [signed-noise](supplementary/stationary-state/signed-noise.pdf). We study the stationary distribution of the driven-dissipative wired Markov chain of activated random walk on an arbitrary finite transient network using a measure-preserving bijection between two-sided instruction stacks conditioned on acyclicity of index-zero jump arrows and stacks conditioned on the absence of a nonzero reverse flow. (found 12 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/signed-noise.tex))
- [shells](supplementary/stationary-state/shells.pdf). We study the continuous random response fields that arise as scaling limits of the driven-dissipative wired Markov chain of activated random walk in dimensions two and three if every subvolume power bound on the infinite-volume cube-count variance fails. (found 13 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/shells.tex))
- [separation](supplementary/stationary-state/separation.pdf). We study the continuous random response fields that arise as scaling limits of the driven-dissipative wired Markov chain of activated random walk in dimensions two and three if every subvolume power bound on the infinite-volume cube-count variance fails. (found 13 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/separation.tex))
- [response](supplementary/stationary-state/response.pdf). For nearest-neighbor activated random walk on $\Z^d$ with sleep rate $\lambda>0$ among independent $\mathrm{Bernoulli}(r)$ sleeping particles, we extend the second-order retention inequality to arbitrary bounded nonnegative increasing functions $F$ of the visit indicators and departure counts. (found 12 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/response.tex))
- [plane](supplementary/stationary-state/plane.pdf). In two-dimensional activated random walk on finite subsets of $\Z^2$ with sleep rate $\lambda\in(0,\infty)$ and wired boundary conditions, active particles perform simple symmetric random walks and fall asleep at rate $\lambda$, while sleeping particles awaken on contact. (found 12 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/plane.tex))
- [sensitivity](supplementary/stationary-state/sensitivity.pdf). We study the continuous random potential fields that arise as scaling limits of the driven-dissipative wired Markov chain of activated random walk in dimensions two and three if every subvolume power bound on the infinite-volume cube-count variance fails. (found 13 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/sensitivity.tex))
- [rewards](supplementary/stationary-state/rewards.pdf). We study the joint distribution of terminal configurations and directed edge jump counts for the driven-dissipative wired Markov chain of activated random walk on an arbitrary finite transient network with positive finite sleep rates. (found 12 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/rewards.tex))
- [reverse](supplementary/stationary-state/reverse.pdf). We show that on every finite transient network with positive finite site sleep rates, the stationary distribution of the driven-dissipative wired Markov chain of activated random walk arises by conditioning independent two-sided stacks of sleep bits and jump directions on the absence of a nonzero reverse self-sustaining flow. (found 12 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/reverse.tex))
- [records](supplementary/stationary-state/records.pdf). We study the scaling family of interval response maps that arises in one-dimensional activated random walk with fixed positive sleep rate if subdiffusive particle-count fluctuation bounds for the wired Markov chain fail. (found 12 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/records.tex))
- [rates](supplementary/stationary-state/rates.pdf). We study the dependence on site sleep rates of the stationary distribution of the driven-dissipative wired Markov chain of activated random walk on an arbitrary finite transient network. (found 12 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/rates.tex))
- [inside](supplementary/stationary-state/inside.pdf). In activated random walk on finite boxes of $\Z^d$ with wired boundary conditions, active particles perform simple symmetric random walks and fall asleep at a positive rate, while sleeping particles awaken on contact with active ones. (found 13 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/inside.tex))
- [levels](supplementary/stationary-state/levels.pdf). In activated random walk on finite boxes of $\Z^d$ with wired boundary conditions, active particles perform simple symmetric random walks and fall asleep at a positive rate, while sleeping particles awaken on contact. (found 13 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/levels.tex))
- [lengths](supplementary/stationary-state/lengths.pdf). In one-dimensional activated random walk on finite integer intervals with wired boundary conditions, hyperuniformity reduces to establishing a subdiffusive power bound on the zero-input boundary-flux residual under a balanced critical-density source. (found 12 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/lengths.tex))
- [jumps](supplementary/stationary-state/jumps.pdf). In activated random walk on finite boxes of $\Z^d$ with wired boundary conditions, active particles perform simple symmetric random walks and fall asleep at a positive rate, while sleeping particles awaken on contact with active ones. (found 12 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/jumps.tex))
- [projection](supplementary/stationary-state/projection.pdf). We study the continuous random response fields that arise as scaling limits of the driven-dissipative wired Markov chain of activated random walk in dimensions two and three if every subvolume power bound on the infinite-volume cube-count variance fails. (found 13 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/projection.tex))
- [layers](supplementary/stationary-state/layers.pdf). In activated random walk on finite boxes of $\Z^d$ with wired boundary conditions, active particles perform simple symmetric random walks and fall asleep at a positive rate, while sleeping particles awaken on contact. (found 13 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/layers.tex))
- [limits](supplementary/stationary-state/limits.pdf). In activated random walk on finite boxes of $\Z^d$ with wired boundary conditions, Levine and Silvestri (2024) conjectured that the infinite-volume stationary distribution is hyperuniform in every dimension. (found 12 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/limits.tex))
- [prefix](supplementary/stationary-state/prefix.pdf). We study ordered instruction histories and state-dependent arrival rewards for the driven-dissipative wired Markov chain of activated random walk on an arbitrary finite transient network with positive finite sleep rates. (found 12 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/prefix.tex))
- [points](supplementary/stationary-state/points.pdf). We study the continuous random response fields that arise as scaling limits of the driven-dissipative wired Markov chain of activated random walk in dimensions two and three if every subvolume power bound on the infinite-volume cube-count variance fails. (found 13 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/points.tex))
- [insertion](supplementary/stationary-state/insertion.pdf). In activated random walk on an arbitrary finite killed network with wired boundary conditions, removing a single vertex and observing the underlying random walk only upon visits to the remaining vertices defines a traced walk network with its own wired stationary distribution. (found 12 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/insertion.tex))
- [feedback](supplementary/stationary-state/feedback.pdf). In activated random walk on an arbitrary finite killed network with wired boundary conditions, we study the effect of returning each exit along a marked set of sink edges independently with probability $t$ as an active particle at a fresh site sampled from a distribution $b$. (found 13 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/feedback.tex))
- [gauss](supplementary/stationary-state/gauss.pdf). In activated random walk on finite boxes of $\Z^d$ with wired boundary conditions, active particles perform simple symmetric random walks and fall asleep at a positive rate, while sleeping particles awaken on contact with active ones. (found 13 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/gauss.tex))
- [gaps](supplementary/stationary-state/gaps.pdf). In one-dimensional activated random walk on a finite integer interval with wired boundary conditions and arbitrary site-dependent positive sleep rates, we analyze the stationary distribution through the commutative quotient algebra generated by the single-site addition operators. (found 12 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/gaps.tex))
- [earlier](supplementary/stationary-state/earlier.pdf). In activated random walk on a finite killed network with wired boundary conditions, we prove that weighting the two-sided acyclic-direction stack representation by increasing tests of earlier departure fields, tests of deterministic stack prefixes below the terminal departures, and strictly separated observations from a second system sharing positive stacks on a subset preserves the positivity class of measures and leaves all future positive stacks fresh. (found 12 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/earlier.tex))
- [critical](supplementary/stationary-state/critical.pdf). In one-dimensional activated random walk on finite integer intervals with wired boundary conditions, active particles perform simple symmetric random walks and fall asleep at a positive rate, while sleeping particles awaken on contact with active ones. (found 12 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/critical.tex))
- [exits](supplementary/stationary-state/exits.pdf). In activated random walk on an arbitrary finite killed network with wired boundary conditions, we establish three unconditional inequalities linking sink exits, final particle counts, and conditional configurations. (found 12 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/exits.tex))
- [paths](supplementary/stationary-state/paths.pdf). We study the driven-dissipative wired Markov chain of one-dimensional symmetric activated random walk with fixed positive sleep rate, under the conditional hypothesis that no power saving below the square-root scale holds for the endpoint net-input responses at the stationary density. (found 12 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/paths.tex))
- [pair](supplementary/stationary-state/pair.pdf). We study additive jump statistics of the driven-dissipative wired Markov chain of activated random walk on an arbitrary finite transient network with positive finite sleep rates. (found 12 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/pair.tex))
- [ceilings](supplementary/stationary-state/ceilings.pdf). In activated random walk on a finite killed network, the stationary distribution under wired boundary conditions can be sampled from two-sided instruction stacks conditioned on the event that the index-zero jump directions contain no directed cycle. (found 12 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/ceilings.tex))
- [boundary](supplementary/stationary-state/boundary.pdf). In one-dimensional activated random walk on a finite integer interval with wired boundary conditions, active particles perform simple symmetric random walks and fall asleep at a positive rate, while sleeping particles awaken upon contact with active ones. (found 12 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/boundary.tex))
- [blocks](supplementary/stationary-state/blocks.pdf). In one-dimensional activated random walk on a finite interval with wired boundary conditions, active particles perform simple symmetric random walks and fall asleep at a positive rate, while sleeping particles awaken on contact with active ones. (found 12 December 2026 · **self-contained** · [TeX](supplementary/stationary-state/blocks.tex))

### The point-source shape (4)

- [split](supplementary/point-source/split.pdf). Start $n$ particles at the origin of $\Z^3$ at a fixed finite positive sleep rate $\lambda$, let $r$ be the radius of the ball of volume $n/\rho_c$ and $s=\lambda/(1+\lambda)$. With probability tending to one, the distance from the origin to the nearest unvisited site differs from $r$ by at most $3s(1-s)\log r/(2\rho_c)$, also for the nearest unvisited site connected to infinity. With the lower bound on the outer radius, more than five ninths of the gap lies outside the ball. It cites [annulus](supplementary/point-source/annulus.pdf), [pair](supplementary/stationary-state/pair.pdf), [volume](supplementary/stationary-state/volume.pdf), [local](supplementary/stationary-state/local.pdf) and [source](results/06-point-source-shape/source.pdf). (found 15 December 2026 · [TeX](supplementary/point-source/split.tex) · [check](supplementary/point-source/split-check.md))
- [inward](supplementary/point-source/inward.pdf). Start $n$ particles at the origin of $\Z^d$, $d\ge4$, at any fixed finite positive sleep rate, and let $r$ be the radius of the ball of volume $n/\rho_c$. With probability tending to one, the nearest site the walk misses lies inward from $r$ by $(1+o(1))\sqrt{(d-1)G(0,0)\log r/(d\rho_c)}$, where $G$ is the Green function. The nearest missed site that is connected to infinity through missed sites lies inward by order $(\log r)^{1/3}$, so filling the enclosed holes changes the order of the inner fluctuation. It also gives the leading constant before filling for internal DLA in dimensions three and higher. It cites [annulus](supplementary/point-source/annulus.pdf) and [source](results/06-point-source-shape/source.pdf). (found 15 December 2026 · [TeX](supplementary/point-source/inward.tex) · [check](supplementary/point-source/inward-check.md))
- [annulus](supplementary/point-source/annulus.pdf). Start $n$ active particles at the origin of $\Z^d$ at any fixed finite positive sleep rate, and let $r$ be the radius of the ball of volume $n/\rho_c$. In dimensions three and higher, with high probability, the visited set lies between the balls of radii $r-C\log r$ and $r+C\log r$, so with [excursions](supplementary/point-source/excursions.pdf) the gap is of order $\log r$. In dimensions four and higher the inward fluctuation is at most $C_\varepsilon(\log r)^{1/2+\varepsilon}$, so almost all of the gap lies outside the ball. In the plane the gap is at most $C_\varepsilon r^{1/2+\varepsilon}$. It cites [source](results/06-point-source-shape/source.pdf), [local](supplementary/stationary-state/local.pdf), [plane](supplementary/stationary-state/plane.pdf) and [volume](supplementary/stationary-state/volume.pdf). (found 15 December 2026 · [TeX](supplementary/point-source/annulus.tex) · [check](supplementary/point-source/annulus-check.md))
- [excursions](supplementary/point-source/excursions.pdf). Start $n$ active particles at the origin of $\Z^d$, $d\ge2$, at any fixed finite positive sleep rate. With probability tending to one, the outer and inner radii of the visited set differ by at least a constant times $\log n$, and the outer radius exceeds the radius computed from the visited volume by at least a constant times $\log n$. This disproves the $\sqrt{\log r}$ part of [conjecture 1](CONJECTURES.md#1-fluctuations-of-the-point-source-shape) in dimensions three and higher. (found 15 December 2026 · **self-contained** · [TeX](supplementary/point-source/excursions.tex) · [check](supplementary/point-source/excursions-check.md))

### Other results (1)

- [omission](supplementary/other/omission.pdf). We study activated random walk on an arbitrary finite transient network with positive finite sleep rates and killing at a sink, allowing self-loops. (found 13 December 2026 · **self-contained** · [TeX](supplementary/other/omission.tex))
