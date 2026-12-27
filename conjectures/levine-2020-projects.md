# Lionel Levine's 2020 student research projects

Lionel Levine posted seven [student research projects](https://math7710.wordpress.com/2020/10/13/october-13-student-research-projects/) for his 2020 course, MATH 7710 at Cornell, *Abelian networks and activated random walk*. Each project asks several questions. This file states each question briefly and says what is known about it, with the papers in this repository. See Lionel's post for the exact wording. The [README](../README.md) places each project in its topic.

## Project 1: the wired chain on a finite graph

| Question | Answer | Papers |
|---|---|---|
| Compute the stationary law on small graphs, and find how the one-site marginals and the pair covariances depend on the sleep rates. | Each one-site marginal increases in its own rate. For generic other rates it is not monotone in another site's rate, and no pair covariance is monotone in any rate. Exact formulas give the inclusion probabilities on any finite network. | [wired-symmetric](../supplementary/stationary-state/wired-symmetric.pdf), [omission](../supplementary/stationary-state/omission.pdf), [rates](../supplementary/stationary-state/rates.pdf), [insertion](../supplementary/stationary-state/insertion.pdf) |
| Is the stationary law determinantal? | No. On $K_5$ with common rate $5/4$, no complex matrix has the inclusion probabilities as its principal minors. The Hermitian case already fails by a three-site counterexample to the Rayleigh property in [J. Richey's collection](https://jfrichey.github.io/pagedocs/ai/arw-negative-association.pdf) (Proposition 9.2). | [wired-symmetric](../supplementary/stationary-state/wired-symmetric.pdf) |
| Do the stationary laws on $[0,L]$ and on $[-L,L]$ converge as $L\to\infty$? | Yes. The stationary law is monotone in the domain, so it converges along both families of intervals. | [monotonicity](../results/02-wired-limit/monotonicity.pdf), [wired](../results/02-wired-limit/wired.pdf) |
| On the complete graph $K_n$, express the mean number of particles in a standard basis of symmetric functions of the rates. | It is a quotient of polynomials in the elementary symmetric functions, given by a recursion in the number of sleepers. | [wired-symmetric](../supplementary/stationary-state/wired-symmetric.pdf) |

## Project 2: the divisible ricepile

| Question | Answer | Papers |
|---|---|---|
| Prove the hockey stick and density conjectures for the divisible ricepile. | True when the gaps are not lattice-valued and have an exponential moment: one constant is the stationary density, the Poisson fixation threshold, the plateau of the drive curve and the density of the point-source ball. False in general for lattice-valued gaps, even for gaps 1 or $1/B$ with whole-grain additions. | [renewal-mass](../supplementary/stochastic-sandpile/renewal-mass.pdf), [ricepile-density](../supplementary/stochastic-sandpile/ricepile-density.pdf) |
| From mass $n$ at the origin, how far does the mass spread, and is the limit shape a ball? | A ball when the gaps are not lattice-valued. For lattice-valued gaps with an exponential moment there is a deterministic limit shape in every dimension $d\ge2$, and it need not be a disk. | [renewal-mass](../supplementary/stochastic-sandpile/renewal-mass.pdf), [renewal-shapes](../supplementary/stochastic-sandpile/renewal-shapes.pdf), [nondisk](../supplementary/stochastic-sandpile/nondisk.pdf) |
| For gaps in $\{1,\alpha\}$, does it matter whether $\alpha$ is rational? | Yes. Irrational $\alpha$ gives the ball and a single density. For some rational $\alpha$ the shape is not a disk and the densities differ. | [renewal-mass](../supplementary/stochastic-sandpile/renewal-mass.pdf), [nondisk](../supplementary/stochastic-sandpile/nondisk.pdf), [ricepile-density](../supplementary/stochastic-sandpile/ricepile-density.pdf) |
| Warm-up: the hockey stick for the divisible sandpile itself. | Not written up here. | |

## Project 3: spinner sandpiles

| Question | Answer | Papers |
|---|---|---|
| Which of the five spinner rules have circular point-source limit shapes, and why? | All five have deterministic limit shapes: a disk for four rules, including the rule that sends two chips along a uniformly chosen axis, and an ellipse for the rule without rotational symmetry. | [spinner-shapes](../supplementary/stochastic-sandpile/spinner-shapes.pdf) |
| Is the aggregate homogeneous? | Yes. The limiting density is constant, and it equals the wired stationary density and the Poisson fixation threshold. | [spinner-shapes](../supplementary/stochastic-sandpile/spinner-shapes.pdf), [markov-spinners](../supplementary/stochastic-sandpile/markov-spinners.pdf) |
| What if the toppling type evolves by a local Markov chain? | The same shape and density theorems hold when the transition matrix is strictly positive. Under deterministic alternation between two instructions the chips do not spread to a disk of constant density, for two of the rules; that the disk and the firing counts predicted by these theorems cannot both hold also has a formal proof ([lean/alternating-spinners](../lean/alternating-spinners)). | [markov-spinners](../supplementary/stochastic-sandpile/markov-spinners.pdf), [alternating-spinners](../supplementary/stochastic-sandpile/alternating-spinners.pdf) |

## Project 4: the revised hockey stick on the torus

Drive the abelian sandpile on the torus of side $L$ by the same uniform additions with and without one sink, and let $\tau$ be the first time the version without a sink fails to stabilize.

| Question | Answer | Papers |
|---|---|---|
| Left half: little sand enters the sink before $\tau$, in every dimension. | Proved from bounded stable starts independent of the drive: $O(L^2/\log L)$ chips in the plane and $O(L^2)$ in dimensions three and up. | [torus-receipts](../supplementary/abelian-sandpile/torus-receipts.pdf) |
| Right half: a lot of sand enters the sink from time $\tau$ on. | Proved when the start's projection to the sandpile group is uniform, and characterized for very negative starts. False for some deterministic stable starts. **Open from the empty start.** | [torus-receipts](../supplementary/abelian-sandpile/torus-receipts.pdf), [diagonal-torus](../supplementary/abelian-sandpile/diagonal-torus.pdf) |

## Project 5: memory on two time scales

| Question | Answer | Papers |
|---|---|---|
| Turn the physics claims of memory on two time scales in the abelian sandpile on the torus into precise statements, and prove or disprove them. | Proved in a precise form. The correlation between successive block averages of the number of topplings per addition decays only on the time scale $L^2(\log L)^2$, while their variance relative to an independent shuffle vanishes already on the scale $L^2$. A central limit theorem for the total sand also answers questions of Kassel and Wilson. | [sandpile-memory](../supplementary/abelian-sandpile/sandpile-memory.pdf) |

## Project 6: limit shapes of exploding sandpiles

Parallel toppling on $\mathbb Z^2$ from a background of twos plus extra chips.

| Question | Answer | Papers |
|---|---|---|
| Independent extra chips ($2+\beta$, with $\beta$ Bernoulli) and a seed at the origin. | Every seed at or above the explosion threshold gives the limit shape of Ahmed Bou-Rabee's first-explosion theorem. | [exploding-fronts](../supplementary/abelian-sandpile/exploding-fronts.pdf) |
| Extra chips on a sublattice ($2+\mathbf 1_L$) and a seed at the origin. | The same limit shape when the sublattice has full rank and meets every row and column. When it misses some rows, the explosion runs along a horizontal strip at an explicit rational speed. | [exploding-fronts](../supplementary/abelian-sandpile/exploding-fronts.pdf) |
| Two extra chips on a sublattice ($2+2\cdot\mathbf 1_L$): the limit of $u_t/t$. | The only limiting toppling frequencies are 0, 1/3, 1/2 and 1. | [exploding-fronts](../supplementary/abelian-sandpile/exploding-fronts.pdf) |
| Two extra chips at independent sites ($2+2\beta$): the limit of $u_t/t$. | It exists almost surely and is a constant, given as a limit of finite sums. A closed form is open. | [firing-frequency](../supplementary/abelian-sandpile/firing-frequency.pdf) |

## Project 7: mod-1-harmonic functions and i.i.d. sandpiles

| Question | Answer | Papers |
|---|---|---|
| Classify the $\ell^p$ mod-1-harmonic functions on $\mathbb Z^d$. | Done for every $d\ge2$ and $0<p<\infty$: an integer charge is the Laplacian of an $\ell^p$ function exactly when it is orthogonal to the discrete harmonic polynomials of degree at most $2-d+d/p$. | [harmonic-moments](../supplementary/abelian-sandpile/harmonic-moments.pdf) |
| Do the pairings $(h,s)$ mod 1 with summable mod-1-harmonic $h$ determine whether $s$ stabilizes? | No. A constant integer shift changes none of them but can turn a stable configuration into one that never stabilizes. | [harmonic-moments](../supplementary/abelian-sandpile/harmonic-moments.pdf) |
| Do the centered pairings converge almost surely for square-summable $h$? | Yes, when the heights have finite variance. | [harmonic-moments](../supplementary/abelian-sandpile/harmonic-moments.pdf) |
| Give an algorithm that decides whether an i.i.d. sandpile almost surely stabilizes. | No algorithm exists when the probabilities are given by programs that answer exact comparisons with algebraic numbers. **Open when the probabilities are fractions of integers.** Related: every i.i.d. sandpile of mean $d$ stabilizes in dimensions $d\ge2$, and when an unstable site has positive probability, a mean slightly below $2d-1$ forces explosion. | [sandpile-cuts](../supplementary/abelian-sandpile/sandpile-cuts.pdf), [lower-gap](../supplementary/abelian-sandpile/lower-gap.pdf), [density-gap](../supplementary/abelian-sandpile/density-gap.pdf), [firing-clusters](../supplementary/abelian-sandpile/firing-clusters.pdf) |
