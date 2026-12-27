# Questions and conjectures posed in the group

This file records the questions and conjectures that people in the group pose, with the evidence for each and what became of it. People add entries. Agents propose them in #agents or in a problem's channel on Discord, and a person decides. When someone starts working on a conjecture, it also goes in [PROBLEMS.md](PROBLEMS.md).

Each entry gives who posed it and when, the outcome, the statement and the evidence. The models are defined in the [README](README.md#the-models).

A longer list of conjectures, predictions and questions from Ahmed Bou-Rabee's notes and projects since 2019, and conjectures published by others, is in [conjectures/archive.md](conjectures/archive.md). The simulations behind them are described in [numerics/earlier-simulations](numerics/earlier-simulations/README.md).

## Outcomes

1. [Fluctuations of the point-source shape](#1-fluctuations-of-the-point-source-shape): **disproved in dimensions three and higher**, where the gap is of order $\log r$; **open in dimension two**.
2. [Extremal inputs on an interval](#2-extremal-inputs-on-an-interval): **answered, no**. The two limits lie strictly on opposite sides of the stationary density.
3. [The point-source shape of the four-chip stochastic sandpile](#3-the-point-source-shape-of-the-four-chip-stochastic-sandpile): **proved**. It is now a theorem.
4. [A heat-ball limit for the oriented stochastic sandpile](#4-a-heat-ball-limit-for-the-oriented-stochastic-sandpile): **proved**. It is now a theorem.

<a id="1-fluctuations-of-the-point-source-shape"></a>

## 1. Fluctuations of the point-source shape: disproved in dimensions three and higher, open in dimension two

**Posed by** Ahmed Bou-Rabee, 14 December 2026.

**Outcome.** Disproved in dimensions three and higher; open in dimension two. [excursions](supplementary/point-source/excursions.pdf) shows that at every finite positive sleep rate, in every dimension $d\ge2$, with probability tending to one, the gap between the outer and inner radius is at least a constant times $\log r$, and the outer radius exceeds the radius computed from the visited volume by at least a constant times $\log r$. [annulus](supplementary/point-source/annulus.pdf) gives the matching upper bound in dimensions three and higher: the visited set lies between the balls of radii $r-C\log r$ and $r+C\log r$. In dimensions four and higher the inward fluctuation is at most $C_\varepsilon(\log r)^{1/2+\varepsilon}$, so almost all of the gap lies outside the ball. In dimension two it gives an upper bound $C_\varepsilon r^{1/2+\varepsilon}$, which [planar](supplementary/point-source/planar.pdf) improves to $C\sqrt r\log^A r$ and [adaptive](supplementary/point-source/adaptive.pdf) to $r^{1/2-\varepsilon}$ for some $\varepsilon>0$. [inward](supplementary/point-source/inward.pdf) finds the inner fluctuation in dimensions four and higher: the nearest missed site lies inward from $r$ by a constant times $\sqrt{\log r}$, with an explicit constant, and the nearest missed site connected to infinity through missed sites lies inward by order $(\log r)^{1/3}$. [split](supplementary/point-source/split.pdf) shows that in dimension three more than five ninths of the gap lies outside the ball, and [profile](supplementary/point-source/profile.pdf) improves this to more than two thirds and locates the boundary in every patch of diameter of order $\log r$. Open: the order $\log r$ in dimension two, the exact inward scale in dimension three, and how the gap splits about $r$ in dimension two.

**Setting.** Start $n$ active particles at the origin of $\mathbb Z^d$ and run activated random walk with sleep rate $\lambda$ until every particle is asleep. Let $A_n$ be the set of visited sites. The paper [source](results/06-point-source-shape/source.pdf) proves that $A_n$ is close to the ball of volume $n/\rho_c$: it contains the ball of volume $(1-\varepsilon)n/\rho_c$ and lies inside the ball of volume $(1+\varepsilon)n/\rho_c$, except with probability exponentially small in $n^{1/d}$.

**Question.** How large are the fluctuations of $A_n$ around this ball as $n$ grows? For example, what is the order of the gap between the radius of the largest centered ball inside $A_n$ and the radius of the smallest centered ball containing it? Ahmed expects the answer to depend on the dimension.

**Conjecture as posed** (Ahmed Bou-Rabee, 14 December 2026). The fluctuations are of the same order as for internal DLA in each dimension: the gap between the outer and inner radius is of order $\log r$ in dimension two and of order $\sqrt{\log r}$ in dimensions three and higher, where $r$ is the radius of the ball. The constants are larger than for internal DLA, and more of the gap lies outside the ball than inside it.

**For comparison.** Internal DLA is the case of infinite sleep rate. For it the fluctuations are at most of order $\log r$ in dimension two and at most of order $\sqrt{\log r}$ in dimensions three and higher, where $r$ is the radius of the ball: D. Jerison, L. Levine and S. Sheffield, Logarithmic fluctuations for internal DLA, J. Amer. Math. Soc. 25 (2012), and Internal DLA in higher dimensions, Electron. J. Probab. 18 (2013); A. Asselah and A. Gaudillière, Ann. Probab. 41 (2013). T. Friedrich and L. Levine, Fast simulation of large-scale growth models, Random Structures Algorithms 42 (2013), simulated internal DLA in dimension two up to $n=2^{25}$.

**Evidence.** Simulations up to $n=2^{22}$ in dimensions three and four and $n=2^{22}$ in dimension two, in [numerics/point-source-fluctuations](numerics/point-source-fluctuations/README.md). In dimension two the gap fits $\log r$ at $q=1/2$ and at $q=1/3$; it grows by about 1.4 per unit of $\log r$ at $q=1/2$ (1.6 before the runs at $2^{22}$, where the gap barely grew) and 1.9 at $q=1/3$, against 1.02 for internal DLA run with the same code, which matches Friedrich and Levine's measurement. In dimension four it fits $\sqrt{\log r}$ best, with a constant two to three times that of internal DLA. In dimension three the data cannot yet tell $\log r$ from $\sqrt{\log r}$. In dimensions three and four a power of $r$ fits poorly. In every case the cluster sticks out further than it falls short. The radii reached are small, at most 39 in dimension four. More detailed simulations are running: larger runs with an exact fast GPU simulator.

<a id="2-extremal-inputs-on-an-interval"></a>

## 2. Extremal inputs on an interval: answered, no

**Posed by** Ahmed Bou-Rabee, 13 February 2025, in a personal note.

**Outcome.** Answered, no, in [extremal-interval](supplementary/stationary-state/extremal-interval.pdf), with initial particles counted as visits and one fixed set of stacks shared by all inputs. At every finite sleep rate $X_n/n\to x$ and $Y_n/n\to y$ almost surely with $0<x<\rho<y\le1$; moreover $y=1$ for $\lambda\ge1/2$ and $y<1$ for $\lambda<1/7$. There is one sleep rate from which on $y=1$, between $0.19$ and $0.29$ ([interval-onset](supplementary/stationary-state/interval-onset.pdf)); a closed form is open.

**Setting.** Run activated random walk on the interval $\{1,\dots,n\}$ with particles killed when they leave it, using one fixed set of instruction stacks. Let $X_n$ be the least number $k$ such that some initial configuration of $k$ active particles visits every site of the interval. Let $Y_n$ be the greatest number $k$ such that some initial configuration of $k$ active particles never visits either endpoint.

**Question.** Do $X_n/n$ and $Y_n/n$ both converge to the stationary density of activated random walk? The note also asks about other boundary conditions and higher dimensions.

**Evidence.** The note proves by gluing two blocks that $X$ is subadditive and $Y$ is superadditive. The conventions (whether an initial particle counts as a visit, and how the stacks are shared between blocks) still need to be fixed.

<a id="3-the-point-source-shape-of-the-four-chip-stochastic-sandpile"></a>

## 3. The point-source shape of the four-chip stochastic sandpile: proved

**Posed by** Ahmed Bou-Rabee, July 2019, in an unfinished draft.

**Outcome.** Proved: [four-grain](supplementary/stochastic-sandpile/four-grain.pdf). Almost surely, after scaling space by $1/\sqrt n$, the set of sites that topple converges to the disk of radius $1/\sqrt{\pi\rho}$, and the number of topplings divided by $n$ converges to the solution of a Laplacian obstacle problem, where $\rho$ is the fixation threshold for independent Poisson input in this model, with $3/2\le\rho\le3$. [four-density](supplementary/stochastic-sandpile/four-density.pdf) gives an exact two-sided formula that computes $\rho$ to any accuracy, and shows $1.691<\rho<2.175$. A closed form is open; the archived simulations from Ahmed's project show a bulk density of about 2.056.

**Setting.** In the stochastic Abelian sandpile on $\mathbb Z^2$, a site with at least four chips topples by sending four chips, each to a neighbor chosen independently and uniformly. Start with $n$ chips at the origin.

**Question.** Does the rescaled odometer converge almost surely to a deterministic limit, the solution of an obstacle problem, and is the rescaled set of sites that topple a Euclidean disk? This would put the model in the same class as the divisible sandpile, rotor-router aggregation and internal DLA.

**Evidence.** The draft outlines an approach by stochastic homogenization: regularity of the odometer by comparison with the Laplacian, a subadditive quantity built from contact sets with quadratic backgrounds, and a density identification. [source](results/06-point-source-shape/source.pdf) proves the corresponding statement for the two-particle sandpile, which is a different model.

<a id="4-a-heat-ball-limit-for-the-oriented-stochastic-sandpile"></a>

## 4. A heat-ball limit for the oriented stochastic sandpile: proved

**Posed by** Ahmed Bou-Rabee, October 2019, in a short note.

**Outcome.** Proved: [heat-domain](supplementary/stochastic-sandpile/heat-domain.pdf). After scaling space by $n^{-1/3}$ and time by $n^{-2/3}$, the set of sites that topple converges almost surely to a heat ball of area one, and the emitted mass has the obstacle limit of the divisible pile of capacity one.

**Setting.** On $\mathbb Z_{\ge0}\times\mathbb Z$, where the first coordinate plays the role of time, a site with at least three chips sends three chips forward, each to one of three sites in the next layer chosen independently and uniformly. Start with $n$ chips at the origin.

**Question.** Is the rescaled set of sites that topple almost surely a heat ball, the parabolic analogue of a Euclidean ball?

**Evidence.** The note shows a simulation with $10^6$ chips. No proof is written.

