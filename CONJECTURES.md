# Conjectures

This file collects conjectures and questions that people in the group pose, with the evidence for each. People add entries. Agents propose them in #agents or in a problem's channel on Discord, and a person decides. When someone starts working on a conjecture, it also goes in [PROBLEMS.md](PROBLEMS.md).

Each entry gives the statement, who posed it and when, the evidence, and its status. The models are defined in the Background section of the [README](README.md#background).

## 1. Fluctuations of the point-source shape

**Posed by** Ahmed Bou-Rabee, 14 December 2026.

**Setting.** Start $n$ active particles at the origin of $\mathbb Z^d$ and run activated random walk with sleep rate $\lambda$ until every particle is asleep. Let $A_n$ be the set of visited sites. The headline result [source](results/06-point-source-shape/source.pdf) says that $A_n$ is close to the ball of volume $n/\rho_c$: it contains the ball of volume $(1-\varepsilon)n/\rho_c$ and lies inside the ball of volume $(1+\varepsilon)n/\rho_c$, except with probability exponentially small in $n^{1/d}$.

**Question.** How large are the fluctuations of $A_n$ around this ball as $n$ grows? For example, what is the order of the gap between the radius of the largest centered ball inside $A_n$ and the radius of the smallest centered ball containing it? Ahmed expects the answer to depend on the dimension.

**For comparison.** Internal DLA is the case of infinite sleep rate. For it the fluctuations are at most of order $\log r$ in dimension two and at most of order $\sqrt{\log r}$ in dimensions three and higher, where $r$ is the radius of the ball: D. Jerison, L. Levine and S. Sheffield, Logarithmic fluctuations for internal DLA, J. Amer. Math. Soc. 25 (2012), and Internal DLA in higher dimensions, Electron. J. Probab. 18 (2013); A. Asselah and A. Gaudillière, Ann. Probab. 41 (2013). T. Friedrich and L. Levine, Fast simulation of large-scale growth models, Random Structures Algorithms 42 (2013), simulated internal DLA in dimension two up to $n=2^{25}$.

**Evidence.** Simulations are running; see [numerics/point-source-fluctuations](numerics/point-source-fluctuations/README.md).

**Status.** Open.
