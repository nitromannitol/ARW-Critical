# Mathematical tests of predictions from the physics literature

16 December 2026 · Astra open problems (Ahmed Bou-Rabee) · GPT-6.3 Astra

How much of a sandpile's critical behavior can be read off from a stationary density? On the square lattice even the answer to the density question depends on the toppling rule. For two independently routed grains the driven density agrees with the fixed-energy threshold (E1). For deterministic toppling of four grains the best simulations put the two very close together, and exact equality in the plane is still open (D1). Avalanche exponents ask more of a theory than either density question.

This survey starts from [Dhar's review of abelian models](https://arxiv.org/abs/cond-mat/9808047v2) and his [lectures on exactly solved models](https://arxiv.org/abs/cond-mat/9909009v1), especially §§8–12. It follows backward and forward citations and subject searches through December 2026. It collects **72 groups of tests**, including solved benchmarks, competing claims and questions suggested by data.

| Section | What to look for |
|---|---|
| [A](#a-which-configurations-recur-and-with-what-probabilities) | Stationary weights, spectra, least mass, cutoff and choices of outgoing edges |
| [B](#b-directed-avalanches-in-two-or-more-dimensions) | Duration, size, neighboring avalanches, forecasting and outflux |
| [C](#c-the-undirected-abelian-sandpile) | Waves, dissipation, heights, the identity, shapes and tagged grains |
| [D](#d-fixed-energy-and-the-choice-of-initial-condition) | Thresholds, offsets, finite-size fits and periodic activity |
| [E](#e-the-abelian-manna-model-and-variants) | Density, avalanches, relaxation, fluctuations and transport |
| [F](#f-conserved-lattice-gases-and-facilitated-exclusion) | Update conventions, critical lengths, persistence and strips |
| [G](#g-random-organization-and-density-fluctuations) | Structure factors, conserved noise and long-range interactions |
| [H](#h-symmetric-activated-random-walk) | Fixation, critical activity, stationary laws, avalanches and remixing |

## How to read the tests

* Each section states its own conventions. The order of taking the size, time and critical limits is part of the question. In particular a finite system observed before absorption, a stationary system with drive and loss, and the final state after infinite-lattice fixation can give different answers.
* The sources give exact calculations, scaling arguments, simulations or open problems. Where they leave choices open, the tests specify one model, statistic or limit. A question motivated by a plot may be stronger than anything claimed by the authors. Quoted estimates and their reported uncertainties are numerical targets. They do not assert exact identities or rigorous intervals.
* Results marked proved or disproved give the relevant references or a short argument. Other tests remain open. Equation and theorem numbers refer to the linked versions. The [conjecture archive](archive.md) gives more on the mathematical questions and their origins.
* Write $f(x)=x^{a+o(1)}$ for $\log f(x)/\log x\to a$ in the indicated limit, $f\sim g$ for ratio tending to one and $f\asymp g$ for ratio bounded above and below by positive constants. Write $1\ll r\ll L$ for $r\to\infty$ with $r/L\to0$. An asymptotic mass function $c n^{-\tau}$ with $\tau>1$ gives tail exponent $\tau-1$. A tail test alone does not determine point probabilities.

## A. Which configurations recur, and with what probabilities?

“Manna model” covers several different processes. In all the finite models here drive at independent uniform sites, with complete stabilization after each addition, on the stated connected domain with loss across its boundary. Write $\pi$ for the stationary law on stable configurations and $N$ for their total mass. Recurrence here means positive stationary probability.

### A1. The least mass on a rectangle

On $[1,\ell]\times[1,m]$ in the square lattice, topple at height at least two. Send one grain each east and west, or one each north and south, choosing a fresh fair axis at each toppling. [Dhar](https://arxiv.org/abs/cond-mat/9902137v2), §§2, 5–6, (20)–(25), conjectures that for **every** positive pair of side lengths
$$
\min_{\pi(\eta)>0} N(\eta)=\left\lceil\frac{(\ell-1)(m-1)}{2}\right\rceil.
$$
Thus the minimum density tends to $1/2$ as both lengths grow, without an aspect ratio restriction. He gives a construction for the upper bound, small checks and a tiling lower bound of $1/3$ on the limiting density. A forbidden empty $2\times2$ square alone gives only $1/4$. [Choure](https://arxiv.org/abs/1210.4244v1), §§4–5, gives tests and constructions of forbidden patterns. The [spinner shape theorem](../supplementary/stochastic-sandpile/spinner-shapes.pdf) concerns the typical aggregate. **Settled in the repository.** [Minimum-rectangle](../supplementary/stationary-state/minimum-rectangle.pdf), Theorem 1, proves the formula for every rectangle. Each black unit square on a checkerboard accounts for a distinct surviving grain from the last toppling at one of its corners.

### A2. A spectrum on the interval

Now use sites $1,\ldots,L$ and sinks $0,L+1$. Topple at height at least two by sending **two independent** fair nearest-neighbor jumps. [Sadhu and Dhar](https://arxiv.org/abs/0809.2615v1), model A, (14), Table 1 and pp. 7–8, ask whether a solution
$$
h_0=h_{L+1}=1,\qquad h_{i-1}+h_{i+1}=2\delta_i h_i,\quad \delta_i\in\{-1,1\},
$$
has an interior zero for *some* choice of signs exactly when $L\equiv3\bmod4$. The zero allows two sign strings to give the same joint eigenvalues. **Settled.** They give one implication. [Campailla, Kaiser, Sava-Huss and Überbacher](https://arxiv.org/abs/2612.07571v1), §3.3, Proposition 3.4 and Lemma 3.3, give both, with $m=L+1$.

A separate numerical claim of Sadhu and Dhar, (30) and §7, p. 11, says the second largest eigenvalue of the uniform addition chain tends to $1/2$ as $L\to\infty$. **False.** Theorem 1.1(ii) and Proposition 3.3 of the later paper exhibit nontrivial real eigenvalues tending to $3/5$. The lower bound already contradicts the claim, regardless of completeness.

### A3. The extremes of the stationary weights

For the chain in A2, Sadhu and Dhar, Fig. 2 and §7, identify the most likely state with the full state and the least likely with the empty state. A test is whether
$$
\pi(\mathbf0)\le\pi(\eta)\le\pi(\mathbf1)
$$
for every stable $\eta$ and every $L$. Their data through $L=12$ also suggest that $\log(\max_\eta\pi(\eta)/\min_\eta\pi(\eta))/(L\log L)$ has a finite strictly positive limit, fitted near $0.94$. This is a separate asymptotic question. Exact half-toppling sampling in [Campailla and Forien](https://arxiv.org/abs/2507.01572v2), Theorem 2.3, does not by itself identify either extremizer.

**Settled in the repository.** [stationary-extremes](../supplementary/stochastic-sandpile/stationary-extremes.pdf) proves both inequalities, strictly for $L\ge2$. [stationary-ratio](../supplementary/stochastic-sandpile/stationary-ratio.pdf) proves that the second limit exists and equals the stationary density.

### A4. Density profile and the approach to infinite volume

For the same chain put $\rho_L(i)=\pi(\eta_i=1)$, $\bar\rho_L=L^{-1}\sum_i\rho_L(i)$. Sadhu and Dhar, (34)–(35) and Tables 2–3, fit the reciprocal density. One asymptotic reading is that there are $b,B>0$, $0<\gamma<1$ and $\rho>0$ such that, for each fixed $0<x<1$,
$$
 L^\gamma\big(\rho_L(\lfloor Lx\rfloor)^{-1}-\rho^{-1}\big)
 \longrightarrow b\big(x^{-\gamma}+(1-x)^{-\gamma}\big),\qquad
 L^\gamma\big(\bar\rho_L^{-1}-\rho^{-1}\big)\longrightarrow B .
$$
A bounded fitted shift of the distance has no effect in these tests. The fit gives $\gamma\simeq0.639$, $\rho\simeq0.953$. The authors cite a simulation estimate $0.94885(7)$ for the latter. Neither estimate is an exact constant. The limit of the spatial average without a correction is established in the repository, as explained next. **Open.** The profile and the correction to the spatial average remain unproved.

### A5. What density predicts about the driven chain

Campailla et al., §5, Conjectures 5.1–5.6, make further predictions for A2. Let $\rho_{\rm fix}$ be the supremum of the means for which i.i.d. Poisson data on $\mathbb Z$ stabilize locally almost surely. Let $A_n$ include the origin and all sites visited starting from $n$ grains there on the otherwise empty line. The predictions $\bar\rho_L\to\rho_{\rm fix}$ and $n/|A_n|\to\rho_{\rm fix}$ in probability follow from the first theorem of [stored-chips](../supplementary/stochastic-sandpile/stored-chips.pdf), which also gives exponential concentration and almost sure shape.

Two further predictions are convergence in law on every finite window about the middle of the interval and
$$
\frac{t_{\rm mix}(\varepsilon)}{L}\longrightarrow\rho_{\rm fix}
\qquad(0<\varepsilon<1)
$$
for worst-start total variation. Even the weaker limit $t_{\rm mix}(\varepsilon)/t_{\rm mix}(1-\varepsilon)\to1$ for $0<\varepsilon<1/2$ is of interest. Theorem 1.2 of Campailla et al. and [wired-mixing](../supplementary/stationary-state/wired-mixing.pdf) give order $L$. That order does not settle cutoff or local convergence. The exact complete-graph theorem of Campailla and Forien, Theorem 2.1, gives concentration at $1/2$ for the looped complete graph with a single sink.

### A6. Random subsets of incident edges

In [Beck-Tiefenbach and Kaiser](https://arxiv.org/abs/2603.16304v1), §5, Conjectures 5.1–5.3, the threshold is the degree. At a toppling select each incident edge independently with probability $p$ and send one particle along each selected edge, keeping unshipped particles. Null topplings can be skipped for $p>0$. At $p=0$ the literal rule never stabilizes an unstable site. The continuous limit of the nonempty rule sends just one grain.

The authors predict strict decrease of $\rho_G(p)=E_\pi N/|V|$ with $0<p\le1$ on every finite graph with nonsink set $V$, or at least $\rho_G(p)>\rho_G(1)$ for every $p<1$. **Boundary case.** Both strict formulations already require a qualification. If the sink is the center of a star, all nonsinks have threshold one and the only stable state is empty. The substantive tests include the non-strict inequalities on all graphs and strictness on wired squares. Fig. 1 reports simulations on a $100\times100$ box.

On the wired $n\times n$ square, with four edges per site including sink edges, the authors predict a $p_*\in(0,1)$ such that the probability of a nearest-neighbor left-to-right crossing of sites of height three tends to one for fixed $0<p<p_*$ and to zero for fixed $p_*<p\le1$. Figs. 2–3 suggest $p_*\simeq0.64$ and, separately, that at $p_*$ the expected fraction of height-three sites tends to the critical probability of independent square-lattice site percolation. Correlations matter in the latter test. **Open.** Both limits remain unproved.

### A7. A point source for the subset rule

With $n$ grains at zero, write $D_n$ for sites that topple at least once. For the line with $p=1/2$, Conjecture 5.4 of Beck-Tiefenbach and Kaiser predicts that for every $0<\varepsilon<1$,
$$
[-(1-\varepsilon)n/2,(1-\varepsilon)n/2]\cap\mathbb Z
\subset D_n\subset [-(1+\varepsilon)n/2,(1+\varepsilon)n/2]
$$
with probability tending to one. [Beck-Tiefenbach, Kaiser and Überbacher](https://arxiv.org/abs/2605.10361v1), Theorems 1.1–1.2, prove the interval law for the extreme occupied sites for all fixed $0<p<1$ and normal marginal fluctuations divided by $\sqrt n$ of variance $(1-p)/12$. In nearest-neighbor routing, each site strictly between an occupied extreme and the origin had to send a grain. An extreme toppled site that ever sends outward leaves an occupied site just beyond it. If it never sends outward, its last nonempty toppling leaves at least one grain there. Thus the endpoints differ by at most one, which settles the stated test.

Section 5 of Beck-Tiefenbach, Kaiser and Überbacher suggests a disk on the plane for fixed $0<p<1$. A precise test is existence of $r(p)>0$ such that the lattice disks of radii $(r(p)\pm\varepsilon)\sqrt n$ sandwich $D_n$ with probability tending to one for every $0<\varepsilon<r(p)$. Here the choices of the directions within a toppling depend on the number sent. The independent-jump theorem in A5 does not apply directly. **Settled in the repository.** [Subset-disk](../supplementary/stochastic-sandpile/subset-disk.pdf), Theorem 1.1, proves this sandwich almost surely for every fixed $0<p<1$. The radius is $r(p)=1/\sqrt{\pi\rho(p)}$, where $\rho(p)$ is the limiting stationary mean height on wired squares. The stationary density concentrates with volume-exponential tails and the limiting height inside the disk is $\rho(p)$ in the weak sense.

## B. Directed avalanches in two or more dimensions

Use layers indexed by $j=0,1,\ldots$. In total dimension two a layer is $\mathbb Z$. Equivalently, first take the width of a periodic layer to infinity at fixed depth. At threshold $b$ start with independent uniform heights in $\{0,\ldots,b-1\}$. This law is stationary on a finite cylinder. Conditional on the arrivals from above, stabilization rotates each fresh uniform residue. A drive confined to the top layer need not be irreducible, so the choice of stationary law matters. Unless specified otherwise add one grain at the top origin and **condition on a first toppling**. Write $Z_j$ for the number of topplings in layer $j$, $T$ for the number of nonempty layers, $S_H=\sum_{j<H} Z_j$ and $S=S_\infty$. In this convention $E Z_j=1$ in B1–B2. Time here counts layers, even if a site topples many times.

### B1. More than two downward neighbors

At threshold $K\ge2$ send one grain to each of $K$ consecutive sites in the layer below, using the same offsets at every site. [Dhar, Pruessner, Expert, Christensen and Zachariou](https://arxiv.org/abs/1511.06088v2), §§II–IV, after (32), and §VI, give an exact second moment calculation for $K=3$ and numerical comparisons for $K=2,3,4$. Their duration and size predictions are
$$
 P(T>t)=t^{-1/2+o(1)},\qquad P(S>s)=s^{-1/3+o(1)}.
$$
A second moment alone gives only one side on survival. **The predictions follow from known methods.** No site can topple twice. Given the previous layer, the toppling indicators are independent with probabilities equal to the fractions of toppled parents. This is the discrete-time voter model starting from a single one, an identification already made for the nearest-neighbor model by [Dhar](https://arxiv.org/abs/cond-mat/9909009v1), §8.3. In particular [Sun](https://arxiv.org/abs/math/0501141v1), §1.1 and Corollary 4.1.2, gives $P(T>t)\sim1/(\sigma\sqrt{\pi t})$ for odd $K$ with centered offsets of variance $\sigma^2$.

For clarity, all $K$ admit short order bounds. Tracing two voters backwards to their meeting gives $E Z_t^2=\sum_z P_z(\tau_0\le t)$ for the difference of independent parent walks. Indeed, sum over the common translation of the two starting sites to count the common ancestor at zero once. This is the expected range through $t$, at most $C\sqrt{t+1}$ by the martingale maximal inequality. Cauchy–Schwarz gives the lower survival bound. Until extinction at least one extreme child has probability $1/K$, so the martingale $Z_j$ has conditional variance per step bounded below. Stop at zero or at level $R$. The stopped martingale is at most $KR$, hence its second moment is at most $KR$ and the mean stopping time is $O(R)$. The hitting probability of the upper level is at most $1/R$. Take $R=\lceil\sqrt t\rceil$. For size, the upper bound follows by splitting at $H\asymp s^{2/3}$ and using $E S_H=H$. Conversely $E S_H^2=O(H^{5/2})$ by Cauchy–Schwarz. The upper tail already proved gives $E[S_H\wedge s]=O(s^{2/3})$. Take $H$ a large constant times $s^{2/3}$ and use Cauchy–Schwarz on $S_H\mathbf1_{\{S>s\}}$.

### B2. Random routing and multiple topplings

At threshold two each of the two grains independently chooses the left or right downward neighbor with probability $1/2$. On the diagonal lattice these are offsets $\pm1$ on the appropriate parity class. [Kloster, Maslov and Tang](https://arxiv.org/abs/cond-mat/0005528v3), (1)–(3), pp. 2–4 and Figs. 1–2, and [Paczuski and Bassler](https://arxiv.org/abs/cond-mat/0005340v2), scaling analysis before “Averaging over Noise”, predict
$$
 P(T>t)=t^{-3/4+o(1)},\qquad P(S>s)=s^{-3/7+o(1)}.
$$
The corresponding finite-depth test is $E S_H^q=H^{(7q-3)/4+o(1)}$ for each fixed $q\ge1$. The predicted transverse radius tail is $P(R>r)=r^{-3/2+o(1)}$ for the maximum distance from the starting vertical through all toppled sites. These tests concern exponents. A scaling function or a point probability asymptotic would say more.

At depth $t$ given $T>t$, the proposed powers for $Z_t$, number of distinct toppled sites, number of sites with odd arrivals and mean number of topplings per toppled site are respectively $3/4,1/2,1/2,1/4$, in conditional probability on a logarithmic scale. The odd arrivals give exact independent fair signs in the flux increment, conditional on the routing to that layer. The claim about how many there are, the passage to continuous noise and the first-passage scaling require further work.

[Alcaraz and Rittenberg](https://arxiv.org/abs/0806.1303v1), (83)–(84) and Fig. 9, found effective duration **density** exponents near $1.78$ for a different rule that can leave one grain at the toppling site (see Aneva and Brankov, (1), as distinguished from (2)). They explicitly allow for larger-scale corrections. [Aneva and Brankov](https://arxiv.org/abs/1101.2822v1), introduction, (2) and discussion, contrast this with $7/4$ and give exact finite transition and extremal calculations. The tail predictions do not follow from those finite calculations.

**Tests of universality.** [Pastor-Satorras and Vespignani](https://arxiv.org/abs/cond-mat/0007131v1), §II, Fig. 1 and Table I, support the same two-dimensional exponents for two grains sampled either with or without replacement from three consecutive children. Use the same tail and moment tests for each. In total dimension $d\ge3$ take the $2(d-1)$ nearest transverse neighbors in the next layer and send a fixed batch of $b$ grains independently uniformly at threshold $b$. Test $b=2$ and $b=2(d-1)$ separately. The mean-field prediction of Kloster et al., p. 4, reads $P(T>t)=t^{-1+o(1)}$, $P(S>s)=s^{-1/2+o(1)}$, $E S_H^q=H^{2q-1+o(1)}$ for $q\ge1$, allowing logarithms in dimension three. Paczuski and Bassler use the second batch convention in their higher-dimensional extension. Their revised analysis just before “Averaging over Noise” counts only transverse dimensions and gives $D=2$ at two transverse dimensions.

**Settled in the repository.** [random-routing](../supplementary/stochastic-sandpile/random-routing.pdf) proves the tails and moments in dimension two with matching bounds, for all the rules above, and the higher-dimensional bounds with their logarithms in dimension three.

### B3. Neighboring large avalanches

On the diagonal square lattice start from the unconditioned product heights in B1 with $K=2$ or B2 with two neighbors. Add at two adjacent sites in the same top parity class. In experiment 1 add simultaneously. Give each toppling site the label of the source of its arrivals, tossing an independent fair coin if both labels arrive, and assign all its topplings to that label. In experiment 2 finish the first avalanche before adding the second. Write $S_1,S_2$ for the two counts by label or by order. [Rajesh](https://arxiv.org/abs/0810.5650v1), (1)–(4), Figs. 2–4 and Table I, predicts joint mass function of degree $-3$ away from the axes. A test insensitive to lattice effects in each of the four cases is
$$
 P(r\le S_1<2r,\ r\le S_2<2r)=r^{-1+o(1)}.
$$
The argument uses dimensional analysis and numerical fits. For deterministic routing there is also a reduction to three walkers up to the first extinction. The passage from two large durations to two areas in fixed bands needs control of both shapes. Conservation alone does not imply this test.

### B4. Can excess mass predict an avalanche?

Use B1 with $K=2$ on a cylinder of height $L$ and $M\sim m\sqrt L$ sites per row, $m>0$, and a uniform top addition without conditioning. Write $N$ for the pre-addition mass and $\epsilon=2N/(LM)-1$. For an event $A$ define the gain at threshold $u$ by
$$
 G_L(u)=P(\epsilon\ge u\mid A)-P(\epsilon\ge u).
$$
[Shah](https://arxiv.org/abs/2508.01182v1), §§II and IV, (16)–(19), (32)–(33), Fig. 10 and §V, predicts $\sup_u G_L(u)\to0$ for height $A=\{T\ge zL\}$, $0<z\le1$, or size $A=\{S_L\ge aL^{3/2}\}$, $0<a<m$. For height the predicted peak is of order $L^{-1/4}$. The paper gives a scaling calculation and simulations. Conditioning fair bits on their total induces sampling without replacement. At this aspect ratio the two boundaries of an avalanche can also meet around the cylinder. **Proved in the repository.** [Mass-alarm](../supplementary/abelian-sandpile/mass-alarm.pdf) proves that the largest gain is asymptotic to a positive constant times $L^{-1/4}$ for both events, and finds the limiting curves. The paper's separate alarms based on waiting since a previous event use different information.

### B5. Which signal has the inverse-square spectrum?

Dhar's 1999 lectures, §12, p. 41, asks about outflux at slow drive. Use B4 with $M=L$, let $Q_k$ be the number of grains lost at the $k$-th addition and $N_k$ the mass just after it. A proposed $1/f^2$ law needs a frequency window. For the centered outflux, one test of an intermediate range is whether for some $0<a<b$ the spectral measure $\mu_Q$ of $Q_k-1$ satisfies
$$
 \frac{\mu_Q([2f,4f])}{\mu_Q([f,2f])}\longrightarrow 1/2
 \quad\text{uniformly for }L^{-b}\le f\le L^{-a},
$$
with nonzero denominators and frequencies in cycles per addition. The band formulation permits a discrete spectrum. The power-law window specifies a test of the proposed spectrum.

**Evidence needs care.** At fixed $L$, $Q_k-1=N_{k-1}-N_k$ exactly, so $\mu_Q(df)=4\sin^2(\pi f)\mu_N(df)$. The literal inverse-square law down to zero is impossible. The [abstract of Lübeck and Usadel](https://doi.org/10.1142/S0218348X9300112X), Dhar's reference [53], reports a near-inverse-square law for **mass** in a different automaton. It gives no support by itself for the outflux test. **Disproved in the repository.** In [outflux](../supplementary/abelian-sandpile/outflux.pdf), Theorem 1, the band ratio tends to 2 for the outflux and to 1/2 for the mass, uniformly on $L^{-b}\le f\le L^{-a}$ for $0<a<b<1$, and for $Lf\to0$ the outflux ratio has liminf at least 2. Every polynomial interval contains a sequence covered by one of these results. Activity during topplings is a third observable.

## C. The undirected abelian sandpile

On $\mathbb Z^d$ topple at height at least $2d$ by sending one grain to each nearest neighbor. Wire the exterior of a box to the sink. Use the uniform recurrent law or its weak limit as centered boxes exhaust the lattice. Unless stated otherwise add a grain at the origin under this infinite-volume law. Let $S$ count topplings, $A$ count distinct toppled sites, $R$ be the largest distance to one, and $T$ count parallel steps with at most one toppling per site per step. Set all four to zero for no avalanche. In a wave topple the origin once, then stabilize the other sites while holding the origin fixed. Repeat while the origin is unstable.

### C1. Planar avalanche exponents

[Dhar](https://arxiv.org/abs/cond-mat/9909009v1), §10.2, (75)–(77), reviews the scaling proposal of Priezzhev, Ivashkevich and Ktitarev with $y=1/2$. Written as four separate predictions in two dimensions, it gives
$$
 P(R>r)=r^{-1/2+o(1)},\quad P(A>n)=n^{-1/4+o(1)},\quad
 P(S>n)=n^{-1/5+o(1)},\quad P(T>n)=n^{-2/5+o(1)}.
$$
It assumes compactness on the scale of the radius, propagation on a length scale $R^{5/4}$ and simple scaling of the number of waves. [Paczuski and Boettcher](https://arxiv.org/abs/cond-mat/9705174v2), on successive waves, and C2 below give numerical grounds for caution. A wave can expand beyond the preceding one.

[Bhupatiraju, Hanson and Járai](https://arxiv.org/abs/1602.06475v2), Theorems 1.2(i), 1.5(i) and 1.9, give lower bounds $r^{-3/4+o(1)}$ for radius and $n^{-3/8+o(1)}$ for area, and infinite mean number of waves. [Bou-Rabee](https://arxiv.org/abs/2610.13940v2), Theorem 1.1, proves almost sure finiteness and gives $P(R>r)\le C(\log(r+2))^{-c}$ with $c>0$. The four powers remain candidates. Finiteness makes the untruncated tail questions well posed.

### C2. Dissipation in a square

In an odd square of side $L$ with central addition let $Q$ be the number of grains lost and write $S_L$ for the total topplings. [De Menech, Stella and Tebaldi](https://arxiv.org/abs/cond-mat/9805045v1), pp. 1–3, (1)–(2) and the moment plots, predict
$$
 P(Q>0)=L^{-1/2+o(1)},\qquad E Q^q=L^{(q-1)/2+o(1)}\quad(q>0),
 \qquad E S_L^q=L^{(5q-1)/2+o(1)}\quad(q\ge1).
$$
These are numerical and scaling claims. At $q=1$ the two moment assertions follow from stationarity and the inverse toppling matrix, respectively. The latter gives one fourth of the expected walk exit time in this normalization, as recalled in Bou-Rabee, §1. The other assertions are stronger. Even the first test concerns a boundary event at a growing scale and does not follow by weak convergence on fixed windows.

### C3. The final wave

In the plane let $W$ count the sites in the last wave, zero if there is none. [Hu, Ivashkevich, Lin and Priezzhev](https://arxiv.org/abs/cond-mat/9908089v2), (2)–(5), use the prediction $P(W>n)=n^{-3/8+o(1)}$ and inversion symmetry to analyze dissipating waves. For their separate joint prediction, let $W_L$ denote the last wave in a centered box of side $L$. For fixed $1<\beta<2$, test whether
$$
 P\big(L^\beta\le |W_L|<2L^\beta,\ W_L\text{ meets the boundary}\big)=L^{-3/4+o(1)}
$$
where here $W_L$ is a set. Restricting $\beta>1$ avoids bands in which the wave is too small to reach the boundary.

The **first** power is accounted for by spanning trees. In a box, Bhupatiraju et al., Corollary 2.8, Lemma 2.10 and §6.2, identify last waves with two-tree forests in which the component of zero omits a neighbor. Attaching zero to any omitted neighbor gives a rooted tree with that component as the past of zero (including zero). Each such forest gives between one and four trees. The two probabilities thus compare within a factor four because the number of recurrent states equals the number of trees. The comparison passes to the limit for fixed $n$ by almost sure finiteness and local convergence of the oriented trees. [Li, Liu and Shiraishi](https://arxiv.org/abs/2605.19419v2), Table 1 and Remark 3.6, give the planar past exponent $3/8$ with a proof outline. This explains the exponent at the level of the cited past estimate. It supplies neither a pointwise mass asymptotic nor the second, two-scale prediction.

### C4. Three dimensions and a revised theorem

[Lübeck and Usadel](https://arxiv.org/abs/cond-mat/9708055v1), §III and conclusion, fit $P(R>r)=r^{-1+o(1)}$, $P(A>n)=n^{-1/3+o(1)}$, $P(T>n)=n^{-3/5+o(1)}$. Neglecting multiple topplings also suggests $P(S>n)=n^{-1/3+o(1)}$. They use compactness and a dynamical exponent $5/3$. Check the version when citing a mathematical resolution. The [first version](https://arxiv.org/abs/2605.19419v1) of Li, Liu and Shiraishi claimed the radius, area and size exponents. In the [December revision](https://arxiv.org/abs/2605.19419v2), Theorems 1.5–1.6 and Remark 5.2, the bounds permit the **intervals**
$$
 [1,1+\alpha]\quad\text{and}\quad [1/3,(1+\alpha)/3]
$$
for the radius and either size exponent, respectively. Here $2-\alpha$ is the growth exponent of the three-dimensional loop-erased walk. Equality at the lower endpoints remains open.

### C5. Logarithmic factors in four dimensions

[Priezzhev](https://arxiv.org/abs/cond-mat/9904054v1), (55)–(59) and the following paragraph, predicts $P(R>r)=r^{-2}(\log r)^{\gamma+o(1)}$ for some $\gamma\in[2/3,1]$ in dimension four, and mean-field size decay above four. Equation (59) concerns a **wave**. Transferring its precise logarithm to the full avalanche would require another argument.

[Hutchcroft and Sousi](https://arxiv.org/abs/2010.15830v2), Corollary 1.9, bound $r^2P(R>r)$ between a constant times $(\log r)^{2/3}$ and $(\log r)^{1+o(1)}$, and $\sqrt n P(X>n)$ for $X=A,S$ between a constant times $(\log n)^{1/6}$ and $(\log n)^{1/2+o(1)}$. This proves the powers and the predicted interval for the lower and upper logarithmic exponents. Existence and identification of a single logarithmic exponent are separate tests. For **every $d\ge5$** [Hutchcroft](https://arxiv.org/abs/1804.04120v2), Theorem 1.7, proves $P(R>r)\asymp r^{-2}$ and $P(S>n)\asymp P(A>n)\asymp n^{-1/2}$. For comparison, [Járai, Ruszel and Saada](https://arxiv.org/abs/1807.01809v3), Theorems 1–2, prove the size order $n^{-1/2}$ on supercritical Galton–Watson trees conditioned to survive with an exponential offspring moment.

### C6. A conjectured rational mean

In dimension two the predicted mean at the origin is $17/8$ in heights $0,1,2,3$. It is $25/8$ when one is added to every label. **Settled.** See [Poghosyan, Priezzhev and Ruelle](https://arxiv.org/abs/1106.5453v1), §2 and conclusion, and [Caracciolo and Sportiello](https://arxiv.org/abs/1207.6074v2), (17)–(18) and §4, for the numerical history, Grassberger's conjecture and exact calculations. [Levine and Peres](https://arxiv.org/abs/1106.2226v3), Theorem 1 and following discussion, relate the limiting spatial mean to the looping constant. This does not determine the critical density of undriven Poisson data.

### C7. Heights near boundaries

Take a bounded smooth simply connected plane domain $U$, a fixed interior point $z$ and the square grid of mesh $h\downarrow0$, wiring all outgoing edges to the sink. Let $D_j$ be the probability of height $j$ at a nearest lattice approximation to $z$ minus the corresponding infinite-plane probability. [Jeng, Piroux and Ruelle](https://arxiv.org/abs/cond-mat/0609284v2), (8.17) and discussion immediately following it, predict a geometry-independent relation. A test throughout this class of domains, after shifting their labels, is
$$
 \frac{48-12\pi+5\pi^2-\pi^3}{2(\pi-2)}D_0
 +(\pi-8)D_1+2(\pi-2)D_2=o(h^2).
$$
Their evidence includes half-plane calculations with open and closed boundaries and a conformal field identification. [Elvidge and Járai](https://arxiv.org/abs/2607.26169v1), Theorem 1.1 and Remark 2, prove $D_0=2c h^2/\operatorname{rad}(U,z)^2+O(h^3)$ for a positive square-lattice constant $c$ and conformal radius $\operatorname{rad}$. They also identify limits of universality under changes of lattice. Their result leaves the higher-height relation to test.

**Settled in the repository.** [boundary-heights](../supplementary/abelian-sandpile/boundary-heights.pdf) proves the relation in this class of domains, with error $O(h^3)$.

### C8. Logarithms in planar height correlations

On the square, honeycomb or kagome lattice with nearest-neighbor distance one, use stable labels **starting at one**. For fixed sublattices and a sequence of sites $x,y$ with $r=|x-y|\to\infty$, let $C_{ab}(x,y)$ be the covariance of the indicators of height $a$ at $x$ and height $b$ at $y$. A strong test of [Liu et al.](https://arxiv.org/abs/2609.10352v1), (12)–(14), Tables 3, 5, 7–8 and discussion, is that
$$
 \frac{r^4 C_{ab}(x,y)}{(\log r)^{\mathbf1_{\{a>1\}}+\mathbf1_{\{b>1\}}}}
 \longrightarrow A_{ab},
 \qquad A_{11}<0,\qquad A_{ab} A_{11}=A_{a1}A_{1b}.
$$
Use one matrix per lattice, independent of direction and choice of sublattice. Testing fixed directions separately is stronger than a radial average. The source combines logarithmic conformal field theory and uniform spanning tree simulations. Its comparisons for higher labels include terms with one minimal height and the pair $(2,2)$.

For the square lattice [Poncelet and Ruelle](https://arxiv.org/abs/1707.09296v2), (5.9)–(5.12), calculate correlations with one minimal label. The minimal-height field also has a rigorous finite-domain scaling theory in [Chiarini, Cipriani, Rapoport and Ruszel](https://arxiv.org/abs/2309.08349v1), Theorem 1.2 and Corollary 3.7. That theory concerns separated points as the mesh vanishes. The general higher-label limits on the kagome and honeycomb lattices remain open.

**Settled in the repository for the kagome lattice, where the test fails.** [kagome-heights](../supplementary/abelian-sandpile/kagome-heights.pdf) shows that already for the minimal height the limit depends on the direction. The higher labels, and the square and honeycomb lattices, remain open.

### C9. The identity on even and odd squares

Write $e_k$ for the recurrent identity on the wired $k\times k$ square. Return to heights starting at zero. [Dhar, Ruelle, Sen and Verma](https://arxiv.org/abs/cond-mat/9408020v1), §7, just before (7.9) through (7.12), report observations of Jean-Louis Ruelle.

* Let $\ell_m$ be the largest side of a central square on which $e_{2m}$ equals two. The macroscopic test $\liminf\ell_m/(2m)>0$ is **proved** by [Kaiser](https://arxiv.org/abs/2612.11003v1), Theorem 1.1. The text of the earlier preprint says “3”, inconsistent with its own $2\times2$ example (7.11) and the later theorem. The early estimate $4m/5$ for the side motivates asking whether $\ell_m/(2m)$ converges, and what its limit is. Kaiser, §7, asks this explicitly. A finite fit need not give the exact limit.
* For every $m\ge1$, is deletion of the central row and column of $e_{2m+1}$ exactly $e_{2m}$, with the deleted central entry zero? Does the same deletion relate the arrays of toppling counts in stabilizing $2e_k$? [Caracciolo, Paoletti and Sportiello](https://arxiv.org/abs/0809.3416v2), p. 3, refer to §7 as proving the relation. That version of §7 gives the observation and examples. The general derivation is unclear. The explicit directed identities later in their paper use a different graph.
* The fit $3.9$ for the growth exponent of the sum of these counts suggests $k^{4+o(1)}$. **Immediate.** The counts solve the Dirichlet toppling equation with right side $e_k$. Hence their sum equals one fourth the sum of $e_k(x)$ times the walk exit time in expectation from $x$. Heights are at most three and two neighboring zeros are forbidden by burning. Thus a positive fraction of the middle half of the box has positive height. Exit times there are of order $k^2$ and everywhere are $O(k^2)$ by stopping squared displacement minus time.

### C10. Straight segments in a point-source aggregate

In the plane start with height $h=0$, $h=1$, or $h(x)=(x_1+x_2)\bmod 2$. Add $n$ grains at the origin. Scale the set of toppled sites by $n^{-1/2}$. Including all sites reached changes bounded distances by at most one lattice spacing. Dhar's 1999 lectures, §12, p. 42 and Fig. 14, suggest a deterministic Hausdorff limit in each case, with nontrivial straight boundary segments, and three different shapes. This is a geometric interpretation of the simulations.

[Pegden and Smart](https://arxiv.org/abs/1105.0111v2), Theorem 1.1, establish a scaling limit for the heights at zero background. [Bou-Rabee](https://arxiv.org/abs/1909.07849v2), Theorem 9.2, treats the odometer for stationary ergodic backgrounds, including a uniform random phase of this checkerboard. [Kalinin](https://arxiv.org/abs/2611.38060v1), Theorem 1, proves the straight pieces for **every** subsequential limit at either constant background. These references distinguish convergence of fields from convergence of sets. They leave the comparison of all three shapes and the facet question for the checkerboard.

**Settled in the repository.** [straight-segments](../supplementary/abelian-sandpile/straight-segments.pdf) proves that all three limits exist, are different, and have straight boundary segments.

### C11. Random multiplicities with equal transfer in all directions

[Selig and Zhu](https://arxiv.org/abs/2208.10202v1), §§1.3–2.3, (4)–(5), start with $N$ grains at the origin of the empty square lattice. At threshold $4M$ send $K$ grains to **each** neighbor with a fresh common $K\sim\gamma$ supported in $\{1,\ldots,M\}$. For each fixed $M$ and law, in particular each of the six families in §1.4, test convergence in probability
$$
 R_N\sqrt{M/N}\longrightarrow c_R,\qquad
 S_N M E[K]/N^2\longrightarrow c_S
$$
to deterministic positive constants, for maximum Euclidean distance reached $R_N$ and total toppling count $S_N$. Their estimates are from simulations and heuristics. The family label alone does not specify a distribution when $M$ changes. The extremal choices $K=M$ and $K=1$ are deterministic. In the first, taking integer parts in units of $M$ reduces the dynamics exactly to the ordinary sandpile. [Four-grain](../supplementary/stochastic-sandpile/four-grain.pdf) randomizes destinations independently. **Settled in the repository.** [Renewal-shapes](../supplementary/stochastic-sandpile/renewal-shapes.pdf), Theorem 1.2 and Corollary 1.3, give both limits almost surely for every fixed $M$ and law, including when the support of $K$ has a nontrivial greatest common divisor.

### C12. Residence time measured in additions

In the stationary chain on an interval or a square of side $L$, add at independent uniform sites. Label a newly added grain. Use parallel relaxation, choosing the departing grains uniformly without replacement at each toppling. For the deterministic sandpile randomly permute them onto the edges. For the stochastic threshold-two version send them independently to uniform neighbors. Let $\mathcal T$ count subsequent additions up to and including the one on which the grain exits, zero if lost immediately. Write $\bar M$ for mean stationary mass. [Dhar and Pradhan](https://arxiv.org/abs/cond-mat/0404019v2), pp. 2–5, (13)–(16) and Figs. 3–5, predict
$$
 P(\mathcal T>t\bar M)\longrightarrow e^{-t}\qquad(t\ge0).
$$
They also simulate cylinders in dimension two. The identity $E\mathcal T=\bar M$ follows by counting particle-time. The general exponential law uses a diffusion approximation with jump rate proportional to local mean activity. Their exact end-drive analysis has different input. The abelian property of the heights does not imply order independence for a labeled grain.

**Settled in the repository.** [residence-time](../supplementary/abelian-sandpile/residence-time.pdf) proves the exponential law for both rules, on intervals and squares.

## D. Fixed energy and the choice of initial condition

Use deterministic toppling as in C on a square torus of side $L$ without sinks. Start at stable height $h$ or a specified stable background. Drive one grain at a time at independent uniform sites until the first addition after which the configuration fails to stabilize. Write $\tau_L$ for this number of additions, **including** the fatal one, and $B_L$ for the total mass at that time divided by $L^2$. Coupling via independent rate-one Poisson clocks at the sites, let $\Lambda_L$ be the time of that addition. For empty start this has the threshold law of [Fey, Levine and Wilson](https://arxiv.org/abs/1001.3401v2), §2. The independent interarrival times replace $\tau_L/L^2$ by $\Lambda_L$ with negligible error in probability. For estimates of fluctuations or exact finite-size formulae keep them distinct.

### D1. Is the planar threshold the stationary density?

For i.i.d. Poisson heights of mean $\lambda$ on $\mathbb Z^2$, let $\zeta_c$ be the supremum of $\lambda$ for which each vertex topples finitely often almost surely. Here are two tests of the traditional conjecture.

1. With empty start, $\Lambda_L\to\zeta_c$ almost surely, for instance using independent clocks across volumes. This is Fey, Levine and Wilson, Conjecture 2.2, with a coupling specified.
2. $\zeta_c=17/8$. See their Conjecture 1.1 and [Vespignani, Dickman, Muñoz and Zapperi](https://arxiv.org/abs/cond-mat/0003285v1), §V and note [72], who give $2.1250(5)$ and suggest exact agreement. Fig. 1 and Tables 1–3 of Fey et al. support $\lim E B_L>17/8$, near $2.125288$, with a fitted correction of order $L^{-1.7}$.

**Check.** The general identification fails. Fey et al., Theorem 3.1, give the doubled-edge cycle limit as the root of $x=(5-e^{-2x})/2$ versus stationary $5/2$. For $K_n$ their Theorem 4.1 separates $n-O(\sqrt{n\log n})$ from $n/2+O(\sqrt n)$. Neither graph settles the square. [Lower-gap](../supplementary/abelian-sandpile/lower-gap.pdf) and [density-gap](../supplementary/abelian-sandpile/density-gap.pdf) give strict lower and upper bounds inside $(2,3)$ for the infinite-plane Poisson threshold. Its position relative to $17/8$ remains open. The numerical comparisons do not settle the first test either.

### D2. An offset of a single grain per site, and deeper deficits

For constant $h=-1$, does $B_L\to17/8$ in probability? [Poghosyan, Poghosyan, Priezzhev and Ruelle](https://arxiv.org/abs/1104.3548v1), §§III–V and Figs. 5–8, describe close or exact agreement for their $h_0=0$, using labels shifted by one. Exact equality in the limit is the stronger test. Their broader expectation concerns increasingly negative $h$.

For a fixed finite graph the latter question about threshold **mass** is settled by [Levine](https://arxiv.org/abs/1402.3283v2), Theorem 2 and Corollary 5, with his sink convention. For the growing square torus and **every** integer sequence $h_L\to-\infty$, [torus-receipts](../supplementary/abelian-sandpile/torus-receipts.pdf), second theorem, gives $B_L\to17/8$ in probability. It does not assert equality for a fixed finite deficit.

There is a second prediction that appreciable **loss** begins at the free threshold. In the same experiment, make one vertex a sink from the beginning and let $D_t$ count its receipts, including direct additions. A test for each fixed $h\in\{-1,0,1,2\}$ and $\varepsilon>0$ is
$$
 D_{\tau_L-1}/L^2\to0,\qquad
 P(D_{\tau_L+\lfloor\varepsilon L^2\rfloor}>\delta L^2)\to1
 \quad\text{for some }\delta=\delta(\varepsilon,h)>0 .
$$
Convergence in the first assertion is in probability. The first theorem of torus-receipts gives that assertion. [Diagonal-torus](../supplementary/abelian-sandpile/diagonal-torus.pdf) refutes the extension to arbitrary deterministic stable starts. Its construction does not have constant height.

### D3. Checkerboards and a logarithmic fit

Use even $L$ and heights $(a,b)$ on the two parity classes. [Park](https://arxiv.org/abs/1001.3359v2), (37), §IV A, Table I and Fig. 3, finds numerical thresholds for $(0,1),(1,1),(0,2),(2,2)$ near $2.12504,2.133914,2.11715,2$, respectively. Tests are that $B_L$ converges in probability to a constant $\theta_{ab}$ in each case and
$$
 2=\theta_{22}<\theta_{02}<\theta_{01}<\theta_{11}.
$$
A separate distributional test, suggested by the histograms for $(0,1),(0,2)$, is convergence of $(B_L-E B_L)/\sqrt{\operatorname{Var} B_L}$ to a standard normal. It does not concern the last background.

For **all twos** the specific provisional fit (39) is
$$
 E B_L-2\ \approx\ 0.65(\log_2 L)^{-0.8}.
$$
A weaker test of its extrapolation is $E B_L-2=(\log L)^{-4/5+o(1)}$. Park explicitly calls this a crude estimate. The mechanism of a compact growing cluster has precedent in [Fey, Levine and Peres](https://arxiv.org/abs/0901.3805v2), Proposition 1.4, which proves explosiveness on a background of twos with an i.i.d. positive density of extra ones on the infinite lattice. This is not a rate for $\tau_L$.

### D4. Does critical decay forget the initial pattern?

Park, §IV B, (40) and Fig. 4, starts instead at the given checkerboard plus independent Poisson additions of mean $\lambda$ per vertex in the thermodynamic limit. Use parallel updates, one toppling per active site per step. Let $a_{ab}(t,\lambda)$ be the probability that a site is active at time $t$, averaged over the two parities, on the infinite plane. Put
$$
 c_{ab}=\inf\{\lambda\ge0:\liminf_{t\to\infty}a_{ab}(t,\lambda)>0\}.
$$
The predictions for $(0,1),(1,1),(0,2)$ are $c_{ab}+(a+b)/2=\theta_{ab}$ and $a_{ab}(t,c_{ab})=t^{-\delta+o(1)}$ with a **common** $\delta$, fitted as $0.38\pm0.01$. The correction exponent $0.3$ in the plots is a fitting choice. Sustained positive activity is a stronger property than failure of fixation. A torus simulation at one size cannot exchange these limits. Both identifications remain open.

### D5. Short cycles on a square torus

Put $\lfloor u L^2\rfloor$ grains independently uniformly on the torus. Run deterministic parallel topplings indefinitely, with no additions. Denote the eventual least period by $P_L$ and the average fraction of sites toppling over one such period by $a_L$. [Bagnoli, Cecconi, Flammini and Vespignani](https://arxiv.org/abs/cond-mat/0207674v2), Figs. 1–3 and (4)–(6), report plateaus. Three different tests follow.

* For $3<u<4$, $P_L=2$ and $a_L=1/2$ for all sufficiently large $L$ and all allocations. **Proved.** [Wang and Lannan](https://arxiv.org/abs/2608.04153v1), Theorem 1.2, prove the interval $2|E|-|V|<\mathrm{mass}<2|E|$ on every finite connected simple graph.
* At $u=4.25$ does $P(P_L=8)\to1$, along even $L$? The authors suggest period selection from a growing histogram peak. This remains open.
* Does $E_u a_L+E_{7-u}a_L\to1$ for each fixed $0<u<7$? The update exactly complements activity under $z\mapsto7-z$, but this map need not take one random allocation law to the other. The authors note the gap. This test concerns those allocation laws, including the rounding above.

For a different initial law, uniform on the chip-firing classes of the given mass, the limiting activity is a continuous nondecreasing function of $u$ with a plateau at every rational value in $(0,1)$: [torus-staircase](../supplementary/abelian-sandpile/torus-staircase.pdf).

### D6. A critical random cycle

On a cycle of length $n\ge3$, choose the initial word **uniformly among** words in $\{0,1,2,3\}^n$ of sum $n$. At every parallel step each site at height at least two sends one grain to each neighbor. Write $P_n$ for the least period reached. [Dall’Asta](https://arxiv.org/abs/cond-mat/0601267v1), pp. 1–4 and Fig. 3, conjectures
$$
 P(P_n=n)\longrightarrow1.
$$
The same test at sum $2n$ is equivalent by $z\mapsto3-z$. The source gives a structural analysis of possible periodic states and counts small basins of attraction. Counting just the periodic words would sample a different distribution. The period-two theorem in D5 covers the strict interval between these two endpoint masses on a cycle. **Settled in the repository.** [Critical-cycle](../supplementary/abelian-sandpile/critical-cycle.pdf), Theorem 1, proves the limit at both endpoint masses. The probability of a shorter period is asymptotic to $1/n$ for odd $n$ and $2/n$ for even $n$. Periods strictly between two and $n$ have total probability at most $n^{-3+o(1)}$.

## E. The abelian Manna model and variants

Unless specified otherwise, a site of height at least two releases exactly two grains to independent uniform nearest neighbors. In driven experiments stabilize between independent uniform additions, use the stationary law in a cube of side $L$ and lose particles on exit. In fixed-energy experiments use i.i.d. Poisson initial heights on $\mathbb Z^d$, each active site toppling at rate one. Write $\rho_c(d)$ for the threshold for almost sure local fixation.

### E1. Density and the first correction to mean field

[Wei and Pruessner](https://arxiv.org/abs/1902.07793v2), Table I and (8), estimate the critical density by a multitype branching approximation. Three tests suggested by the comparison of driven density and criticality are

* the random stationary density tends to $\rho_c(d)$ in probability as $L\to\infty$ for every fixed $d$,
* $1/2<\rho_c(d)<1$ for each finite $d$,
* $d(\rho_c(d)-1/2)\to1/4$ as $d\to\infty$.

**Settled in the repository.** [Stored-chips](../supplementary/stochastic-sandpile/stored-chips.pdf), first theorem, gives exponential concentration. [Campailla, Forien and Taggi](https://arxiv.org/abs/2410.18905v2), Theorems 1.1–1.2, prove $0<\rho_c(d)<1$. The first two theorems of [driven](../results/09-critical-densities-in-high-dimensions/driven.pdf) give the strict lower bound and
$$
 \rho_c(d)=\tfrac12+\tfrac1{4d}+\tfrac1{8d^2}+O(d^{-3}).
$$
Wei and Pruessner do not assert the truncated formula is exact at finite $d$. Their compilation gives numerical targets $0.94882$, $0.7170$, $0.622325$, $0.559780$ at dimensions $1,2,3,5$. Precision at fixed dimension remains a separate problem. Numerical pseudocritical densities can depend on the ensemble and extrapolation.

### E2. Avalanche size, area and time in an open cube

Let $S$ count topplings, $A$ count distinct sites receiving a particle (including the drive), and $T$ be elapsed time when each update chooses an active site uniformly and increments time by the reciprocal of the current number of active sites. [Huynh, Pruessner and Chew](https://arxiv.org/abs/1106.0406v1), §§2.1, 2.6 and Tables III–VI, and [Huynh and Pruessner](https://arxiv.org/abs/1201.3234v2), Table VI and the expansion around the upper critical dimension, give a moment analysis. The tests for fixed integers $q\ge1$ are
$$
 E X^q=L^{D_X(q+1-\tau_X)+o(1)}
 \quad(X=S,A,T),\qquad
 D_S(2-\tau_S)=2,\qquad
 D_S(\tau_S-1)=D_A(\tau_A-1)=D_T(\tau_T-1).
$$
Here are their joint fit targets, rounded. $D_T$ is usually denoted by $z$.

| $d$ | $D_S$ | $\tau_S$ | $D_A$ | $\tau_A$ | $D_T$ | $\tau_T$ |
|---|---|---|---|---|---|---|
| 1 | 2.253 | 1.112 | 0.998 | 1.259 | 1.445 | 1.18 |
| 2 | 2.750 | 1.273 | 1.995 | 1.382 | 1.532 | 1.490 |
| 3 | 3.370 | 1.407 | 3.003 | 1.442 | 1.777 | 1.783 |

Compactness suggests $D_A=d$ here. The mean-field prediction from dimension four up is $D_S=4,\tau_S=3/2,D_T=2,\tau_T=2$ at the power level. The first size moment is **exact**. Stationary balance gives $ES$ equal to half the mean exit time of a uniformly started walk, hence of order $L^2$. On the interval it equals $(L+1)(L+2)/12$ by [Pruessner](https://arxiv.org/abs/1208.2069v2), (1)–(4). The other size moments, common gap and area and time exponents do not follow from this equality. The comparison across lattices also suggests the same exponents on square and triangular lattices with corresponding open boxes and uniform choice among all incident edges.

### E3. Loss and logarithmic corrections

[Dickman and Campelo](https://arxiv.org/abs/cond-mat/0301054v1), p. 2, (2) and Tables II–III, study dissipation separately. Use the uniform drive convention for a test in $d=1,2$. With $Q$ the number lost, test $P(Q>0)=L^{-1/2+o(1)}$ in both dimensions. The exact identity $EQ=1$ would then force $E(Q\mid Q>0)=L^{1/2+o(1)}$.

For avalanches without loss a test away from the cutoff is existence of $c>0$, $\tau>1$, $\gamma>0$ with
$$
 P(s\le S<2s,\ Q=0)\sim c s^{1-\tau}(\log s)^\gamma
 \qquad (s\to\infty,\ L\to\infty,\ s/L\to0).
$$
This is an extrapolation of fits, with $(\tau,\gamma)$ near $(1.09,0.70)$ and $(1.30,0.36)$ in one and two dimensions. The dissipative fits use an amplitude depending on $L$. In one dimension the authors fit no logarithm in that sector. Power-level statements about all avalanches, such as E2, cannot alone verify the logarithms.

### E4. Stationary anticorrelations on the line

Use odd lengths and drive at the center, sampling the quiescent configurations just before drive. To specify an invariant ensemble, start from the uniform-drive stationary law, invariant also for a fixed addition by commutation and uniqueness. The fixed-site chain need not select the same component from every start. For heights $h_j$ at offset $j$ from the center let $M_\ell=\sum_{j=-\ell}^{\ell}h_j$. [Willis and Pruessner](https://arxiv.org/abs/1608.00964v2), §II and Figs. 2, 4, report negative correlations and variance fits. Tests as $\ell\to\infty$, $L/\ell\to\infty$ are
$$
 -\operatorname{Cov}(h_0,h_\ell)=\ell^{-1-\kappa_1+o(1)},\qquad
 \operatorname{Var}M_\ell=\ell^{1-\kappa_2+o(1)} .
$$
Their estimates for $\kappa_1,\kappa_2$ are about $0.4,0.37$. Equality would be an additional test. Converting from density variance to count variance adds two to the power. [Paired](../results/03-hyperuniformity-in-one-dimension/paired.pdf), extension to subintervals, and [markov-windows](../supplementary/stationary-state/markov-windows.pdf), first theorem, give a uniform power saving for the count variance. They do not determine either precise exponent.

### E5. Random shifts between avalanches

On an $L\times L$ cylinder, periodic along each row and open at the two ends, after every avalanche with at least one toppling translate each row cyclically by its own independent uniform shift. Continue the uniform drive. Use a stationary law chosen by Cesàro averages from empty. [Chen, Huynh and Pruessner](https://arxiv.org/abs/2311.03513v1), §II, Table I, Figs. 4–6 and discussion, see two slopes. A test independent of the fitted normalizations uses $B_L(s)=P(s\le S<2s)$, $s=\lfloor L^a\rfloor$. Do there exist distinct $\tau_1>\tau_2$ with
$$
 B_L(2s)/B_L(s)\longrightarrow 2^{1-\tau_i}
$$
for every fixed $0<a<0.72$ with $i=1$, and $1<a<2$ with $i=2$? The ranges test the interior of the proposed regimes. Fits give $\tau_1\simeq1.273$, $\tau_2\simeq1.017$ and a cutoff near $L^{2.028}$. The shifts preserve row totals, hence the first moment calculation projected onto rows still applies. They change the correlations seen by the next addition. The crossover remains open.

### E6. Predicting extremes after matching mass

[Orzechowski, Sienkiewicz and Fronczak](https://arxiv.org/abs/2611.19014v1), §§II A–C, (3), (7)–(11) and Table V, call a square-lattice avalanche extreme if $S>0.353 L^{2.75}$. Compare two independent stationary samples with their subsequent additions and routing, given that the first avalanche is extreme, the second is not, and the two initial masses match. With coordinates from $0$ to $L-1$, give a sample $h$ the score
$$
 V(h)=\sum_{j=1}^2\left(\sum_x h(x)\cos(2\pi(x_j+1/2)/L)\right)^2.
$$
This gives their ordering at equal mass, assigning ties at the two constant configurations. Let $p_L$ be the conditional chance the first score wins plus half the conditional tie probability. The data give about $0.92,0.95,0.97$ at $L=32,64,128$. These data suggest the test $\liminf_{L\to\infty}p_L>1/2$. The authors explicitly leave the large-size question open. Neither a density theorem nor a bound on the variance of $V$ alone tests selection by an extreme.

### E7. The active phase on the torus

Use $N=\lfloor\rho L^d\rfloor$ independently uniformly placed particles and unit-rate active sites on the torus. For a finite-size test let $\nu_{L,\rho}$ be the limiting law conditioned on having an active site at time $t$ as $t\to\infty$, from this initial allocation. Use continuous time to remove period issues. Write $a_L(\rho)$ for the expected fraction active under this law. This is one precise interpretation of long surviving trials. The limit in time is part of the test, and sampling schemes that recycle configurations have to be justified for this interpretation.

[Dickman et al.](https://arxiv.org/abs/cond-mat/0101381v1), (3), Figs. 2–4 and conclusions, and Vespignani et al., §V A and Figs. 2–6, suggest
$$
 a_L(\rho)\to a(\rho),\qquad
 a(\rho_c+\Delta)=\Delta^{\beta+o(1)}\quad(\Delta\downarrow0),\qquad
 L^{\beta/\nu_\perp}a_L(\rho_c+xL^{-1/\nu_\perp})\to F(x)
$$
for each fixed real $x$, with $a(\rho)=0$ below $\rho_c$, positive above, and $0<F(x)<\infty$ nonconstant. The half-life for survival starting in $\nu_{L,\rho_c}$ should be $L^{z_{\rm life}+o(1)}$. Simulation targets for $(\rho_c,\beta,\nu_\perp,z_{\rm life})$ are about $(0.94885,0.42,1.81,1.42)$ in one dimension and $(0.71695,0.64,0.82,1.57)$ in two. Both papers implement random sequential time with mean waiting increments. The continuous-time formulation is a test of their scaling interpretation. E1 identifies a density in the open driven chain. It does not identify these conditioned torus exponents.

### E8. Bulk relaxation and the variance of a large block

In E7 with $d=1$, test existence of a local limit $\nu_\rho$ of the conditioned states for fixed $\rho>\rho_c$, with convergence of second moments and invariance under the infinite dynamics. Define $\sigma^2(\rho)=\lim_{m\to\infty}m^{-1}\operatorname{Var}_{\nu_\rho}\sum_{i=1}^m h_i$. [Chatterjee, Das and Pradhan](https://arxiv.org/abs/1711.03793v2), (1), §II and Fig. 1, predict
$$
 D(\rho)=a'(\rho),\qquad
 \sigma^2(\rho)=a(\rho)/a'(\rho),\qquad
 \lim_{\Delta\downarrow0}\sigma^2(\rho_c+\Delta)/\Delta=1/\beta .
$$
One way to test the bulk diffusivity $D$ is to start from independent Poisson counts on the ring with means $g(i/L)$ for smooth periodic $g$ entirely above $\rho_c$. At each fixed $t>0$ let $L\to\infty$ and ask for weak convergence in probability of $L^{-1}\sum h_i(L^2t)\delta_{i/L}$ to $u(x,t)\,dx$, where $\partial_t u=\partial_{xx}a(u)$, $u(\cdot,0)=g$. This preparation makes the continuum claim testable without knowing the equilibrium in advance.

[Tapader, Pradhan and Dhar](https://arxiv.org/abs/2011.01173v2), (8), (19)–(25), predict $z_{\rm rel}=2-(1-\beta)/\nu_\perp$ for relaxation close to criticality. For instance start with a sinusoidal perturbation of wavelength $L$ with profile $\rho_c+L^{-1/\nu_\perp}(2+\cos(2\pi i/L))$. Test whether the time for the expected first Fourier amplitude to halve is $L^{z_{\rm rel}+o(1)}$. One may initialize by rounding cumulative means and differencing, as in their quasiperiodic backgrounds. Their input exponents give $z_{\rm rel}\simeq1.68$. The lifetime in E7, a density relaxation and a time measured within a driven avalanche are different experiments.

Both papers use continuum reasoning and simulations. The microscopic equation for the mean height involves the discrete Laplacian of the **expected local activity**. Closing it by replacing this activity with a function of the local density requires justification.

### E9. A localized perturbation near criticality

Tapader et al., (27)–(37) and Fig. 6, predict a self-similar profile with width exponent $1/(1+\beta)$. They require local excess exceeding the finite-size critical window. Here is a test with that separation built in. For a large spatial scale $R$, put $\epsilon=1/\log R$ and start the line at heights $\lfloor i\rho_c\rfloor-\lfloor(i-1)\rho_c\rfloor$ plus $\lfloor R\epsilon\rfloor$ grains at zero. At time $t R^2\epsilon^{1-\beta}$, $t>0$ fixed, test vague convergence in probability of
$$
 \frac1{R\epsilon}\sum_i (h_i-\rho_c)\delta_{i/R}
 \ \longrightarrow\
 t^{-\omega}\big(b+c x^2 t^{-2\omega}\big)^{-1/(1-\beta)}\,dx,\qquad
 \omega=\frac1{1+\beta}
$$
for some $b,c>0$ making the profile have mass one. The continuum expression solves a fast diffusion equation with diffusivity proportional to the excess raised to $\beta-1$. The scaling of the added mass in this test avoids extrapolating the continuum approximation to a single microscopic grain. The microscopic limit remains open.

### E10. Current and tagged particles

[Mukherjee and Pradhan](https://arxiv.org/abs/2211.14070v3), (45)–(49), (85)–(95) and Figs. 1–2, 6, distinguish three fluctuation tests on the line.

* In the stationary active limit in E8, let $J(t)$ be right jumps minus left jumps across a fixed bond by time $t$. Test $\operatorname{Var}J(t)=t^{1/2+o(1)}$ at each fixed supercritical density. Near criticality their finite-size prediction is $\operatorname{Var}J(uL^z)=L^{z(1/2-\mu)+o(1)}$ at density $\rho_c$ for fixed $u>0$, with $\mu=(\beta+1)/(2\nu_\perp z)$ and $z=z_{\rm rel}$. One precise version initializes with $\nu_{L,\rho_c}$ and conditions on survival for the observation period. They use a truncation of the correlation hierarchy and numerical collapse.
* Tag a uniformly chosen particle out of $N>0$ on the ring and track its lifted displacement $X(t)$, choosing departing labels before drawing the jumps. **Exact without conditioning future paths.** At any finite time $E X(t)^2=2E S(t)/N$ where $S(t)$ counts all topplings. The displacement is a martingale and its mean quadratic variation counts tagged jumps. Summing over the possible tags counts two jumps per toppling. Thus if the mean activity fraction is stationary, $E X(t)^2/(2t)=a_L/\rho_L$ with actual density $\rho_L=N/L$, explaining the proposed self-diffusion identity.
* The approximate closure (23), (93) also gives single-site variance $3a/(2a')$, nearest covariance $-a/(4a')$ and zero covariance beyond one step. **Limitation.** These cannot be exact together with the vanishing near-critical ratio in E8. For $\rho_c<\rho<1$ the variance of a nonnegative integer of mean $\rho$ is at least $\rho(1-\rho)$, which stays positive at $\rho_c$ by E1. This check does not rule out cancellation in the variance per unit length of a large block.

### E11. Rejection at height two

[da Cunha et al.](https://arxiv.org/abs/1405.1134v1), §§2–3.5, (6), Fig. 9 and Table 1, use a square torus, a cap of two at each site, and return a particle to its origin on an attempted jump to a full target. Resolve arrivals in order, so the cap is never exceeded. Fill by uniform attempts skipping full sites. Use the E7 convention for the active quasistationary state, with its own critical density $p_c$. Test $p_c\in(0.7112,0.7114)$, motivated by the simulation estimate $0.7112687(2)$, and a critical moment ratio $E f^2/(E f)^2$ tending to a constant near $1.2354$ for the fraction $f$ of active sites. A separate test of Fig. 9 is
$$
 \operatorname{Cov}(\mathbf1_{\{h_0=2\}},\mathbf1_{\{h_{(r,0)}=2\}})
 =L^{-b+o(1)}r^{-b+o(1)},\qquad b=\beta/\nu_\perp\simeq0.77 ,
$$
as $r\to\infty$ with $r/L\to0$. The size factor reflects the plotted rescaling by $L^b$. The unscaled covariance is at most $E f$ even at short range. These are numerical predictions for a restricted-height chain. The independent-routing proofs in E1 allow arbitrary heights.

### E12. Bulk stress in the Oslo model

Use the symmetric stress dynamics of [Grassberger, Dhar and Mohanty](https://arxiv.org/abs/1606.02553v1), §§II A–B and III A, E, (2), (6), (32), Figs. 4, 7 and 23 and note 30. On $[1,L]$, a site at or above its threshold sends one unit of stress each way and redraws its threshold independently, either two or three with equal probability. Lose stress at **both** ends. Add one at a uniform site after stabilization, with the thresholds initially independent. Use time averages from zero stress for the stationary experiment. Write $S$ for the number of topplings and $T$ for the number of parallel updates (each unstable site topples once per update).

* Test whether mean stress per site is $z_c-L^{-3/4+o(1)}$ for some $1.7325<z_c<1.7327$ and the variance of stress summed over a central block of length $r$ is $r^{1/2+o(1)}$ as $1\ll r\ll L$. Their point estimate is $1.732594(4)$.
* Test $\Pr(S\ge s)=s^{-1/9+o(1)}$ as $1\ll s\ll L^{9/4}$, and $E S^k/E S^{k-1}=L^{9/4+o(1)}$, $E T^k/E T^{k-1}=L^{10/7+o(1)}$ for $k=2,3$. They report substantial finite-size deviations in the size distribution under uniform drive. The rational exponents are conjectures from scaling and simulation. Balance alone gives $E S=(L+1)(L+2)/12$ by averaging half the mean exit time of a simple random walk.

## F. Conserved lattice gases and facilitated exclusion

A site holds at most one particle. Unless specified, a particle is active if **any** nearest neighbor is occupied. Moves go only to empty nearest neighbors. Count an occupied particle with no empty neighbor as active but unable to jump. On the infinite lattice start from independent Bernoulli occupations of mean $\rho$. Write $A(\rho)$ for the limiting probability that the origin holds an active particle, taking time to infinity. Use time averages for discrete dynamics if needed. Existence of this limit, vanishing below a transition $\rho_c$ and strict positivity above are part of the predictions. Irreversibility and the many absorbing states make the choice of limit important.

### F1. Four critical densities for a square lattice

[Goldstein, Lebowitz and Speer](https://arxiv.org/abs/2401.16505v1), §2, Fig. 1 and the following paragraph, distinguish two clocks and two target rules. Use rate-one attempts per particle in continuous time. In discrete time all proposals use the same initial configuration of the step, with a uniform winner at each contested site. In rule 1 choose uniformly among all neighbors, suppressing attempts at occupied sites. In rule 2 choose uniformly among available neighbors. All choices are independent except for the exclusions just described.

| Clock | Target | Estimate of $\rho_c$ on $\mathbb Z^2$ |
| --- | --- | ---: |
| Continuous | 1 | 0.3308 |
| Continuous | 2 | 0.3471 |
| Parallel | 1 | 0.2685 |
| Parallel | 2 | 0.2391 |

One test is that each threshold lies within 0.003 of its tabulated estimate, and $A(\rho_c+\delta)=\delta^{\beta+o(1)}$ as $\delta\downarrow0$, with the **same** $\beta\in(0.60,0.66)$ for all four. The tolerances specify the test here. The authors fit $\beta$ between 0.621 and 0.628 on tori before freezing. [Rossi, Pastor-Satorras and Vespignani](https://arxiv.org/abs/cond-mat/0004242v1), (1) and Figs. 1–2, report $0.23875(5)$ and $\beta\simeq0.63$ for parallel updating with empty targets. Their conflict description leaves some implementation choices, so use the explicit rule above.

The finite-volume freezing statement in §2 of Goldstein et al. requires a size convention. On the odd $L\times L$ torus even a single row has at most $(L-1)/2$ mutually isolated particles. Thus at $(L^2-1)/2$ particles, a density below $1/2$, no frozen configuration exists. Use even side lengths in finite-size tests. This parity issue does not decide the infinite-volume thresholds.

[Kim, Lee and Seo](https://arxiv.org/abs/2609.18885v1), Fig. 1.1, §1.2 and Theorems 2.1, 2.3, 2.5, study a different rule in $d\ge2$. For a move $x\to x+e$ they require an occupied $x-e$. They find a change of recurrent structure at density $1-2^{-d}$ and prove fast absorption at sufficiently small fixed densities. Their theorems leave the table open.

### F2. Two crossover lengths below the transition

In continuous rule 1 on $\mathbb Z^2$ let $\nu_\rho$ be the local distributional limit as time tends to infinity, from the product input. Test existence, support on frozen configurations for $\rho<\rho_c$, and local convergence as $\rho\uparrow\rho_c$. Let $V_\rho(L)$ be the variance under $\nu_\rho$ of particle number in $[1,L]^2$. Goldstein et al., §3, (P1)–(P5), Figs. 2–3 and Remark 1, predict, with $\delta=\rho_c-\rho\downarrow0$, $L\to\infty$ and $0<\gamma_1<\gamma_2$,
$$
 V_\rho(L)\sim
 \begin{cases}
 C_1 L^{\lambda_1} & L\ll\delta^{-\gamma_1},\\
 D\delta^\theta L^{\lambda_2} & \delta^{-\gamma_1}\ll L\ll\delta^{-\gamma_2},\\
 \rho(1-\rho)L^2 & \delta^{-\gamma_2}\ll L .
 \end{cases}
$$
Here $\sim$ means ratio tending to one, $C_1,D,\theta>0$, and $\lambda_1<2<\lambda_2$. The power in the middle and the pure power for its amplitude are the stronger version they discuss. Matching predicts $\gamma_1=\theta/(\lambda_2-\lambda_1)$ and $\gamma_2=\theta/(\lambda_2-2)$. Their illustrative fits are $\lambda_1\simeq1.57$, $\lambda_2\simeq2.47$, $\gamma_1\simeq0.61$, $\gamma_2\simeq1.06$. These rounded fits are not simultaneous exact identities. A separate fixed-density prediction is $V_\rho(L)/L^2\to\rho(1-\rho)$ for each $\rho<\rho_c$. Almost sure finite travel of individual particles would still require quantitative control of the net flux through the box boundary to justify this variance statement.

### F3. A solved analogue and a time-scale correction on the line

For the symmetric continuous-time process on $\mathbb Z$ the critical density is $1/2$. Set $\rho=1/2-\delta$ in F2 and use an interval of length $L$. **Proved** by [Goldstein, Lebowitz and Speer](https://arxiv.org/abs/2407.02652v2), Theorem 1 and Corollary 2, in the joint limit $\delta\downarrow0$, $L\to\infty$.

* For odd $L\ll\delta^{-2/3}$ the variance tends to $1/4$.
* For odd $\delta^{-2/3}\ll L\ll\delta^{-2}$, and even $1\ll L\ll\delta^{-2}$, the variance is asymptotic to $\sqrt{8/\pi}\,\delta L^{3/2}/3$.
* For $L\gg\delta^{-2}$ it is asymptotic to $\rho(1-\rho)L$. At criticality the limiting measure is the equal mixture of the two alternating configurations, giving variance zero or $1/4$ according to parity.

A complementary finite-time test is the freezing time $T$ on a ring of $N$ sites, with rate one on each allowed move. **Proved** by [Blondel, Erignoux, Kim and Lee](https://arxiv.org/abs/2606.15233v1), Theorems 2.1 and 2.3. For fixed subcritical Bernoulli input $T$ lies between two positive density-dependent multiples of $(\log N)^3$ with probability tending to one. For uniform input of exactly $\lfloor N/2-N^{1-\alpha}\rfloor$ particles, $0<\alpha<1$, $\log T/\log N$ tends in probability to $\min(2,4\alpha)$, with an arbitrary convention if $T=0$. The abstract gives the unsquared length exponent. Theorem 2.3 uses the square of the length, as explained in Remark 2.4.

### F4. A macroscopic equation with a frozen region

On the torus of side $L$, accelerate continuous rule 1 to rate one per allowed directed bond. Start independently with occupation probabilities $g(x/L)$ for a smooth profile $0<g<1$ on the unit torus. [Erignoux, Roget, Shapira and Simon](https://arxiv.org/abs/2403.09324v2), (5)–(7), (12) and Figs. 3–4, suggest that at each fixed $t>0$,
$$
 L^{-d}\sum_x \eta_x(L^2t)\delta_{x/L}
  \longrightarrow u(x,t)\,dx,\qquad
 \partial_t u=\Delta A(u),\qquad u(\cdot,0)=g
$$
weakly in probability, with a unique bounded weak solution. Use $A=0$ on the frozen side. In particular, $D(\rho)=A'(\rho)$ in the active phase.

**Known in dimension one.** Here $A(\rho)=(2\rho-1)_+/\rho$ for $\rho>0$. See [Blondel, Erignoux, Sasada and Simon](https://arxiv.org/abs/1805.09000v3), Theorem 2.2 for supercritical profiles, and [Blondel, Erignoux and Simon](https://arxiv.org/abs/1912.09583v3), Theorem 2.4 and (2.7)–(2.9) for the Stefan problem. In $d=2$ the difference of the indicators of occupied active sites at the ends of a bond is exactly the instantaneous net current along it. If both ends are occupied, both indicators equal one. This proves the microscopic gradient identity, leaving the replacement of the indicator by $A$ of the local density to justify. The two-dimensional evidence uses scaling and simulations.

### F5. Two lengths above the transition

In F4 with $d=2$ take the infinite-volume local limiting law at $\rho=\rho_c+\delta$ before sending $\delta\downarrow0$. Write $a$ for the expected number of allowed jumps from the origin per unit time. Let $S_\rho(k)$ be the Fourier series of the occupation covariances at wave vector $k$, assuming summability for $\delta>0$. Write $\chi=S_\rho(0)$ and define $\xi_\times$ as the reciprocal of the first positive frequency along a coordinate axis where $S_\rho$ reaches $2\chi$. One definition of the geometric scale $\xi_\perp$ is the smallest integer $L$ at which the standard deviation of the density in a square of side $L$ is at most $\delta$. Test existence of the scales and
$$
 \begin{aligned}
 A&=\delta^{\beta+o(1)},\quad a=\delta^{b+o(1)},\quad
 D=\delta^{\alpha+o(1)},\quad \chi=\delta^{\gamma+o(1)},\\
 \xi_i&=\delta^{-\nu_i+o(1)}\quad(i=\perp,\times),\qquad
 S_\rho(k)=|k|^{2-2\zeta+o(1)}\quad(\xi_\times^{-1}\ll |k|\ll1),\\
 \beta&=b,\quad \alpha=\beta-1=b-\gamma,\quad
 \gamma=\nu_\times(2-2\zeta),\qquad \nu_\perp(2-\zeta)=1 .
 \end{aligned}
$$
Erignoux et al., (1)–(7), Table I, Fig. 5 and conclusion, estimate $\beta,b\simeq0.62$, $\nu_\perp\simeq0.77$, $\nu_\times\simeq1.8$, $\zeta\simeq0.72$. They predict $\gamma=1$ and find about $1.07$ by a structure factor fit. The positive power in that fit agrees with their scaling relations. The caption also prints a negative power for $\chi$, inconsistent with the displayed fit in the same caption. The authors let fitted critical densities vary with geometry and size. The $0.3361$ of Fig. 5 is a fitting parameter. The length definitions above specify a way to test the scaling argument. The two lengths in F2 concern the frozen side.

### F6. Random sweeps and the dimension of the logarithm

[Lübeck](https://arxiv.org/abs/cond-mat/0104451v2), §II, (6)–(7), Figs. 8–9 and Table I, uses a random sweep on a periodic cube with an initially uniform subset of $\lfloor \rho L^d\rfloor$ occupied sites. At the start of a sweep list all active particles, then visit them in a uniform random order. For definiteness keep membership fixed, use the currently empty neighbors for each move, choose uniformly among these and skip a move if none is available. Take $L\to\infty$ before the long-time limit. For $\delta=\rho-\rho_c\downarrow0$ test the following simulation and scaling predictions. The densities and nonclassical powers are fit targets.

| $d$ | $\rho_c$ | Behavior of $A(\rho_c+\delta)$ |
|---|---|---|
| 2 | 0.34494 | $\delta^{\beta+o(1)},\ \beta\simeq0.637$ |
| 3 | 0.2179 | $\delta^{\beta+o(1)},\ \beta\simeq0.837$ |
| 4 | 0.1571 | $\delta\lvert\log\delta\rvert^{B+o(1)},\ B\simeq0.39$ |
| 5 | 0.1230 | $c\delta(1+o(1)),\ c>0$ |

In dimension four a finer test concerns $\Delta(\rho)$, the limit of $L^4$ times the variance of the active fraction, with the same order of limits. Does $\Delta(\rho_c+\delta)=\Delta_0-\delta\lvert\log\delta\rvert^{\Gamma+o(1)}$ hold with $\Delta_0>0$ and $\Gamma$ near $1.66$? The tables use a pre-freezing steady regime. Conditioning a fixed finite system to avoid freezing forever can change observables.

### F7. Intervals of inactivity

In the active phase of F6 follow a tagged particle. Start the clock at a change from active to inactive, sampling all such starts equally, and write $T$ for the length in sweeps of that inactive run. For example, take a uniform particle, first let $L\to\infty$, then let the observation time tend to infinity in the joint law of indicators at finitely many sweep offsets and condition on a start at offset zero. [Lübeck and Misra](https://arxiv.org/abs/cond-mat/0201471v2), §3, (4)–(6), Fig. 4 and Table 1, suggest
$$
 P(T=t)=t^{-\theta+o(1)}\quad (1\ll t\ll\delta^{-\nu}),\qquad
 \frac{ET^2}{ET}=\delta^{-\nu+o(1)},\qquad ET=\delta^{-\beta+o(1)},\qquad
 \nu(2-\theta)=\beta .
$$
Their local fits $(\theta,\nu)$ are near $(1.41,1.10)$ in two dimensions and $(1.19,1.04)$ in three, approaching $(1,1)$ at and above four. A power of one for a probability mass requires a normalization correction or other departure from a pure power with fixed amplitude. The authors' argument for $1/ET$ proportional to activity needs control of the lengths of active runs as well. Sampling a random inactive time would favor long runs.

### F8. Universal functions on the torus

[Lübeck and Heger](https://arxiv.org/abs/cond-mat/0309165v1), §II, (1)–(2), (6)–(8) and Table I, compare F6, a threshold transfer process (capacity two) and an unlimited-height **all-particle** Manna process. In the last two models an active site has height at least two. List these sites for a random sweep. At each listed site still active, move all particles, independently to uniform nearest neighbors in the unlimited case. With the cap, transfer the two particles successively to uniform neighbors with remaining capacity, retaining a particle if no target is available. For a test of the external field convention, after each sweep independently mark inactive particles with probability $h$ and move the marked particles in random order by the same target rule. Use uniform configurations at the specified total to start, and time averages at fixed $L,h>0$ to select the stationary distribution.

For each $d=2,3$ test existence of common exponents and common nonconstant functions $R_d,V_d$ for the three models. Allow model-dependent positive constants $a,b,c,e$. For each $x\in\mathbb R$, $y>0$ use the nearest representable density to $\rho_c+a x L^{-1/\nu_\perp}$ and $h=b y L^{-\sigma/\nu_\perp}$, with the corresponding zero-field $\rho_c$. For the stationary fraction $f$ of active sites, test
$$
 c L^{\beta/\nu_\perp} E f\to R_d(x,y),\qquad
 e L^{d-\gamma'/\nu_\perp}\operatorname{Var} f\to V_d(x,y),\qquad
 \gamma'=d\nu_\perp-2\beta.
$$
The data collapses suggest $(\beta,\nu_\perp,\sigma)$ near $(0.639,0.799,2.229)$ and $(0.840,0.593,2.069)$ respectively. The precise treatment of a sweep and weak fields above is a choice for testing universality. The authors report a split in one dimension.

### F9. Uniform long jumps

[Lübeck and Hucht](https://arxiv.org/abs/cond-mat/0110225v2), (1)–(3), (8) and Figs. 2–3, replace the destination in F6 by a uniform empty site on the whole torus. For the fixed list convention test a linear onset $A(\rho_c+\delta)\sim c\delta$ and a finite nonzero right limit of $\Delta$, defined as in F6 with $L^d$. The random-sequential fits are near $0.2224$ in one dimension and $0.1244$ in two. The paper explains why the branching approximation, which gives about $0.2679$ and $0.1380$, can miss these values.

**A clock restriction.** Those numerical thresholds cannot apply to rechecking activity at every jump with active particles moving at rate one. Each jump then destroys at least one occupied edge at its origin. Of $L^d-N$ empty destinations, the sum of their occupied degrees is at most $2dN$. At fixed $\rho<1/(2d+1)$ the expected decrease in occupied edges per jump is bounded below by a positive constant for large $L$. The initial edge count is at most $dN$, so the time integral of expected active fraction is uniformly bounded. A positive limiting activity is impossible there. A listed particle in F6 can still jump after its only occupied neighbor leaves.

### F10. Access to the stationary sector on strips

[Chatterjee and Mohanty](https://arxiv.org/abs/1707.09946v1), §§II–IV, (24), (75) and the discussion after Fig. 6, study a different restriction. On the periodic $M\times L$ square grid ($M=2$ has a single transverse edge per column), a particle with **exactly one vacant neighbor** hops to it at rate one. Use the sector with no adjacent vacancies. Each allowed move in the sector has an allowed inverse. Hence the uniform distribution at fixed particle number is stationary. Write $\rho_*=1-\lfloor M/2\rfloor/M$, the lower density bound from individual columns.

For fixed $M\ge2$ and integer particle numbers with $N/(ML)\to\rho\in(\rho_*,1)$, test whether **a single active communicating class** has uniform probability tending to one. This makes precise the authors' presumption about inaccessible and absorbing configurations, motivated by agreement between simulations and a transfer matrix calculation. A question for a more specific initialization is whether the large class also contains a typical arrangement of uniformly placed full columns with the remaining columns chosen uniformly subject to maximal vacancy number in each and no adjacent vacancies. Use counts for which the prescription is feasible.

**Settled in the repository.** [strip-sector](../supplementary/abelian-sandpile/strip-sector.pdf) answers both questions yes, with exponentially small error.

### F11. Width dependence of the activity

Use the same uniform stationary distribution. For fixed width take the limit of the expected fraction of sites having a particle eligible to hop, first $L\to\infty$ at density $\rho$, then $\rho\downarrow\rho_*$. The claim of Chatterjee and Mohanty, §§II–III, especially (49)–(55), is
$$
 A_M(\rho)=(\rho-\rho_*)^{\beta+o(1)},\qquad
 \beta=\begin{cases}
 1 & M=2\text{ or }M\text{ odd},\\
 2 & M=4,\\
 3 & M\ge6\text{ even}.
 \end{cases}
$$
**Check needed for odd widths.** Fig. 3 tests one selected three-column configuration. Equation (55) concerns total activity. The assertion before (52) that no triple of minimum-particle columns can be active fails already at $M=3$. Put the single vacancies of three successive columns in rows $1,0,1$ respectively. The central particle in row $2$ can jump vertically. To decide the exponent one needs the limiting probability of these patterns.

**Settled in the repository. The claim fails for odd widths.** [strip-activity](../supplementary/abelian-sandpile/strip-activity.pdf) proves the exponents for even $M$, and that $A_M(\rho)\to1/(2M)$ as $\rho\downarrow\rho_*$ for odd $M\ge3$.

## G. Random organization and density fluctuations

In the experiment and model of [Corté, Chaikin, Gollub and Pine](https://doi.org/10.1038/nphys891) (abstract), collisions during a driving cycle can eventually cease altogether. The following tests use versions with explicit microscopic rules in later work.

Use periodic boxes of side $L$, a uniform sample of the specified total number of points (independent positions unless exclusion is imposed), and simultaneous updates with independent randomness unless specified. Round totals to the nearest integer. Use the thermodynamic limit before the long-time limit of local laws, with time averaging if necessary. A threshold for activity means a change from zero to strictly positive limiting mean activity per unit volume. Approach that threshold from the specified side. Include existence and translation invariance of the limiting states in each test. For number variance use the cube of side $R$. For spectra use the Fourier transform $S(q)$ of the covariance of the counting measure, including its diagonal, divided by mean density. More precisely take the volume-normalized expected squared modulus of the centered Fourier sum on a large cube divided by density, then send the cube size to infinity at fixed $q\ne0$. A weak version tests the spectral measure against smooth functions supported away from zero and asks for a continuous density there, in units where an independent Poisson sample has $S=1$. Take $|q|\to0$ last. Fixing the total can force the zero mode of a torus to vanish even with a positive small-frequency limit.

### G1. Fluctuations in the absorbing limit

[Hexner and Levine](https://arxiv.org/abs/1407.0146v2), pp. 1–2, Figs. 1–6, (6) and Table I, use four dynamics. In the table a critical limit means the local limit from the absorbing side, followed by $R\to\infty$. Test
$$
 \operatorname{Var}N_R=R^{d-\alpha+o(1)},\qquad S(q)=|q|^{\alpha+o(1)} .
$$
For the sheared system test the power also for the angular average of $S$. Their density-variance exponent is $d+\alpha$.

| Experiment | Critical control, estimate where given | Fit for $\alpha$ |
|---|---|---|
| Parallel rule 2 of F1, square or cubic lattice | $\rho_c\simeq0.2391$ for $d=2$ | $0.45(3)$ in $d=2$, $0.24(7)$ in $d=3$ |
| One-dimensional Manna with **more than two** at a site sending **all** particles independently left or right | $\rho_c\simeq1.6718$ | $0.425(25)$ |
| Overlapping unit intervals, displace each involved center uniformly in $[-1/4,1/4]$ | $\rho_c\simeq0.8692$ | near $0.425$ |
| Unit disks at area fraction $0.2$, all pairs that touch during a shear cycle mark both disks, then independently displace each marked center in a uniform direction by a uniform length in $[0,1/2]$ | $\gamma_c\simeq2.935$ | near $0.45$ |

Specify shear by checking overlaps of the sheared periodic images under $(x,y)\mapsto(x+s y,y)$ for $0\le s\le\gamma$, then kicking in the original coordinates. Count initial overlaps. The fitted agreement between unlike dynamics in the same dimension is the proposed universality. A further test is $\alpha=2-\eta_\perp$. One way to define $\eta_\perp$ in the lattice tests is by $L^d\operatorname{Var}(f)=L^{2-\eta_\perp+o(1)}$ for the active fraction $f$ at criticality in the surviving ensemble of E7 with the corresponding dynamics and time averaging to handle periodicity. This is the integrated activity-covariance interpretation of their scaling relation. Using the same definition for both exponents would make the test circular.

### G2. Three scales on the absorbing side in two dimensions

[Zheng, Parmar and Pica Ciamarra](https://arxiv.org/abs/2009.07187v2), Figs. 1–3 and Supplementary Material on fitting the lengths, use parallel rule 2 and disks with no shear. For the latter use the same kicks as G1, mark exactly the overlapping disks and vary the nominal area fraction $\phi=N\pi/(4L^2)$. The transition is near $0.375$. Write $\delta$ for the deficit from the critical value of density or area fraction, and use the final local law before taking $\delta\downarrow0$.

* Let $r_0$ minimize $\operatorname{Var}(N_R)/R^2$ over positive integers $R$. Let $r_3,r_4$ minimize skewness and maximize excess kurtosis of $N_R$ respectively. Use the first extremum in a tie and include attainment in the test. The predicted powers of $\delta^{-1}$ are about $0.60$ for $r_0$ and $0.715$ for both $r_3,r_4$. The skewness minimum is negative and its magnitude and the kurtosis maximum grow with powers about $0.235,0.50$. The first length estimate revises the $0.8$ suggested in Fig. 2 of Hexner and Levine.
* A longer length near $\delta^{-0.80}$ is inferred from spatial correlations of block averages. One precise test uses $Y_j=N_{r_0}$ in consecutive disjoint squares along an axis. Define the length in spatial units as the reciprocal of $-\limsup_{j\to\infty}\log|\operatorname{Cov}(Y_0,Y_j)|/(jr_0)$. Test the stated power and strict separation from $r_3$.
* Their (1) is a fit for the standardized profile at $r_0$. **Caution about an exact reading.** The proposed shape $e^{Ax}\operatorname{erfc}(Bx)$, normalized on $\mathbb R$ with $A,B>0$, has mean $A/(2B^2)-1/A$, by integrating once by parts and differentiating the normalizing integral. Thus the plotted $A=0.4$, $B=0.7$ cannot describe the entire centered law exactly. A test retaining only the shape of the negative tail is convergence in law of the standardized variable to $Z$ with $-\log P(Z<-x)\sim c x$ as $x\to\infty$ for some $c>0$.

### G3. The depinning prediction

[Wiese](https://arxiv.org/abs/2401.09123v3), (24)–(30), Figs. 1–2, relates the conserved density to the Laplacian of an interface in a continuum theory. Test G1's spectral limit in the **two-grain**, rate-one Manna model of E1 at criticality approached from the absorbing side. Test also the limit from the active side, and equality of these exponents. The prediction $\alpha=4-d-2\zeta$ with depinning roughness exponent $\zeta$ gives
$$
 \alpha_1=1/2,\qquad \alpha_2\simeq0.494,\qquad \alpha_3\simeq0.29 .
$$
The last two use numerical roughness estimates. The field-theory resummation gives $0.4964,0.2868$. Even the proposed exact first value requires connecting the microscopic ensemble to the field theory. This is also distinct from E4's stationary open box. For the roughness comparison one can measure $\zeta$ separately on a periodic interface starting flat with parallel unit advances when the nearest-neighbor discrete Laplacian plus drive plus independent quenched unit Gaussian force at each site and integer height is positive. Take the infinite-volume limit first, set drive to the infimum for positive asymptotic mean speed, and test mean squared height fluctuation on a length scale $R$ against $R^{2\zeta+o(1)}$. To remove a local linear slope use a second difference $u(x+Re_1)-2u(x)+u(x-Re_1)$ after the long-time limit. This choice of discrete interface specifies an additional universality test.

### G4. A reaction system and a competing exponent

In [Ma, Pausch and Cates](https://arxiv.org/abs/2310.17391v1), abstract and field theory, and [Ma, Pausch, Pruessner and Cates](https://arxiv.org/abs/2507.07793v2), 7 December 2026 version, §§II–III, (20) and §V, active particles jump to each neighbor at rate $D>0$, become passive at rate $\mu>0$ and activate passive particles at the same site at rate $\kappa>0$ per ordered active-passive pair. Start all active. Multiple occupancy and independent deactivation, even in the presence of other particles, matter. Approach the transition from above, use total particle number in $S$ and write $a$ for the active density.

* Test a positive finite threshold, $a=(\rho-\rho_c)^{\beta+o(1)}$, and a spectral power at criticality. In $d=1,2,3$ test equality of $\beta$ with that for Manna and **inequality** of the spectral exponents. The revision discusses diffusion noise that can affect the latter even if it does not affect activity scaling. Compare also to the disk model of G2.
* The formal calculations at $d=4-\epsilon$ give $2\epsilon/9+O(\epsilon^2)$ for this spectral exponent and $\epsilon/3+O(\epsilon^2)$ from the depinning mapping. These expansions are evidence for competing predictions. They do not prescribe exact powers on integer lattices by substitution. The revised calculation identifies cancellations it assumes.
* For each integer $d>4$ test the Gaussian prediction of an order-of-limits effect. With $S_\rho(0+)=\lim_{|q|\downarrow0} S_\rho(q)$, is $\lim_{\rho\downarrow\rho_c} S_\rho(0+)=0$ while $\lim_{|q|\downarrow0}\lim_{\rho\downarrow\rho_c} S_\rho(q)>0$? This is a precise version of the notation $0^+$ in that calculation. The outer limit in the second experiment always uses nonzero frequencies.

### G5. Pair transport and the active phase

For the Oslo dynamics of E12 put the stress on a ring with no drive or loss, sample a uniform independent position for each initial stress unit and topple eligible sites at rate one. Define the stationary active state by the limits above, with $a$ its active fraction. [Mukherjee, Tapader, Hazra and Pradhan](https://arxiv.org/abs/2312.11181v2), (85), (113)–(116), predict that at fixed $\rho>\rho_c$,
$$
 S(q)\sim\frac{a(\rho)}{2\rho\,a'(\rho)}q^2,\qquad
 \lim_{R\to\infty}\operatorname{Var}(N_R)\in(0,\infty).
$$
They use a closure for the density current. At criticality approached from above the variance power becomes approximately $1/2$. Compare Wiese's (30) with its moving-interface prediction of a quadratic spectrum. Stress moves one unit **each way** in Oslo. Independent routing in E1 has fluctuations of the center of mass even in a single toppling. Thus extending the quadratic spectrum to the ordinary two-grain Manna process at a fixed active density is a separate, stronger test, in tension with E8.

### G6. What is being counted in a mixture?

[Ma and Torquato](https://arxiv.org/abs/1809.05565v2), §§II–III, Figs. 3–5, use two disk radii, say $1,1/2$, in equal numbers. Use G2 with overlap distances given by sums of radii, nominal area fraction given by the sum of disk areas per unit area, and uniform kick length up to half the root mean square radius. At the absorbing critical limit test a nonvanishing spectrum at zero for the centers, but a spectrum $|q|^{\alpha_V+o(1)}$ for covered area (replace the counting measure by Lebesgue measure on the union of the disks). The simulations give $\alpha_V\simeq0.42\pm0.04$, insensitive to the composition and size ratio in the nondegenerate cases tested. A stronger version asks for a common area exponent for every fixed pair of fractions and unequal positive radii. At zero frequency the single-disk Fourier weights are areas, so the two tests involve different linear combinations of the species densities.

### G7. Long-range displacements of passive particles

[Jocteur, Nardini, Bertin and Mari](https://arxiv.org/abs/2506.14330v1), (1)–(7), Table I, and [Jocteur, Martens, Mari and Bertin](https://arxiv.org/abs/2603.18909v1), §§II–III, (1)–(5) and Table I, study an extension of G2. In two dimensions with unit disks, active particles receive independent kicks of characteristic size one. To fix the unspecified distribution use angle uniform and length uniform on $[0,1]$. Partition the square into unit squares, using a uniformly translated grid fixed throughout the run. A passive particle in square $i$ gets independent centered normal coordinate increments with variance
$$
 \sum_j \frac{c_L A_j}{(1+r_{ij}^2)^p},\qquad
 c_L=\tfrac14\min(1,L^{2p-2}),
$$
where $A_j$ counts active centers in square $j$ and $r_{ij}$ is the periodic distance between square centers. Here $p$ is the authors' $\alpha$ and the tests avoid $p=1$.

* Test a change from sublinear to superlinear onset of mean active fraction, with power $\beta$ in the excess area fraction, as $p$ decreases. Also test a change of sign of $\gamma'$ defined by the divergence of $L^2\operatorname{Var}(f)$ with power $\gamma'$, where $f$ is the active particle fraction. Use $L\to\infty$, time to infinity, then approach criticality from above. The observed pairs are near $(0.62,0.39)$ at $p=3$, $(1.05,-0.10)$ at $p=1.5$ and $(1.82,-1.28)$ at $p=0.5$. The test at $p=0.5$ retains the size-dependent normalization.
* At the critical area fraction in finite volume, run to quiescence, force one uniformly chosen particle active for one step, and repeat at each return. Use the limiting law averaged over avalanche indices. Include almost sure returns and existence of that law in the test. Let $S$ count active particle-steps, $T$ count active steps and $U$ count distinct particles active at least once. For $X=S,T,U$ test $P(X\ge x)=x^{1-\tau_X+o(1)}$ for $1\ll x\ll L^{D_X}$ and $E X^2/E X=L^{D_X+o(1)}$.

| $p$ | $(D_S,D_T,D_U)$ | $(\tau_S,\tau_T,\tau_U)$ |
|---|---|---|
| 0.5 | (1.40, 0.90, 1.40) | (1.40, 1.60, 1.42) |
| 1.5 | (2.00, 1.05, 2.00) | (1.48, 1.80, 1.50) |
| 3 | (2.80, 1.55, 2.00) | (1.28, 1.47, 1.37) |

The avalanche targets are from the 2026 simulations. In particular test $D_U=\min(D_S,2)$ and whether the size exponent has an interior maximum for $0.5\le p\le3$. The activations and the relaxation between forced steps are part of the experiment.

### G8. A fluctuating environment with exact center-of-mass conservation

[Peng, Lei and Ni](https://arxiv.org/abs/2610.21769v2), (1), Fig. 2 and the ideal-gas calculation, use independent Brownian drivers of diffusivity $D>0$ to regulate another species, unit disks. Use number density $0.6$ for each. At each integer step, for each overlapping disk pair count drivers in a circle of radius three at its midpoint. With $u$ independent uniform on $[0,1]$ and $n$ this count, move the two centers apart along their common line by
$$
 \ell=u\left[2+h\left(\frac{n}{9\pi}-0.6\right)\right]
$$
each. Sum displacements over all pairs using the pre-step positions. Test for fixed $0<h\le1$ a positive small-frequency limit $S_B(0+)$ for disks, with $S_B(0+)\asymp h^2$ for small $h$ at fixed $D$. Test also $S_B(q)\asymp |q|^2$ at $h=0$. Thus exact conservation for the disk species might coexist with ordinary large-scale variance. The argument uses linearized fluctuating equations and the data are finite-size.

[Lei, Peng and Ni](https://arxiv.org/abs/2611.05085v2), (7)–(8), propose tuning this power. Replace the drivers by independent symmetric stable flights with single-step characteristic function $\exp(-D|q|^\mu)$, $0<\mu<2$, wrapped onto the torus. For fixed positive $h$ test $S_B(q)=|q|^{2-\mu+o(1)}$.

### G9. A logarithm at the fourth moment boundary

Lei et al., (9)–(12) and Fig. 2, remove the drivers and use reciprocal kicks of a random length drawn once per overlapping pair. Take
$$
 p_b(\ell)=\frac{b}{1+b}\min(1,\ell^{-1-b}),\qquad \ell>0,\ b>2.
$$
Test positive finite asymptotic diffusivity $\lim_{t\to\infty} E|X_t-X_0|^2/(4t)$ for a typical disk in the stationary active state (lift its trajectory before measuring displacement) and
$$
 S_B(q)\asymp
 \begin{cases}
 |q|^{b-2} & 2<b<4,\\
 |q|^2\log(1/|q|) & b=4,\\
 |q|^2 & b>4.
 \end{cases}
$$
The calculation replaces the interacting events by independent pairs at their midpoints. One can verify the logarithm for the **single-event noise** in that approximation. For an independent uniform direction $n$, the squared Fourier change is $4[1-\cos(\ell q\cdot n)]^2$. On $\ell\le |q|^{-1}$ its angular average is comparable to $\ell^4 |q|^4$. The complementary integral is at most $16P(\ell>|q|^{-1})$. At $b=4$ this gives order $|q|^4\log(1/|q|)$, before dividing by a diffusive relaxation rate. This calculation does not establish the interacting spectrum.

## H. Symmetric activated random walk

For this section use the ARW1 convention of [Dickman, Rolla and Sidoravicius](https://arxiv.org/abs/0910.2725v3), §1. Each active particle jumps at rate one to a uniform nearest neighbor of $\mathbb Z^d$. A lone active particle sleeps at rate $\lambda>0$. Arrival wakes a sleeper. Unless otherwise specified use independent Poisson counts with mean $\rho$, initially all active, with fixation threshold $\rho_c(\lambda,d)$. Local fixation means only finitely many active visits at every site almost surely. The jump rate of a lone particle in the authors' simulation convention can differ from one. The same competition probabilities need not give the same physical times.

### H1. Density, phase diagram and the mean-field limit

Dickman et al., §2 (end), Conjecture 1 and Problems 1, 3.

* **Proved for this model.** $0<s\le\rho_c<1$ for $s=\lambda/(1+\lambda)$. See [Rolla](https://arxiv.org/abs/1906.05037v2), Theorem 7.1, and [Asselah, Forien and Gaudillière](https://arxiv.org/abs/2210.04779v2), Theorem 1.1.
* The approximation $\rho_c\simeq s$ is **false as an equality** already on the line by Rolla's Corollary 4.4. It is **asymptotically correct**. [Junge, Kaufman and Meisel](https://arxiv.org/abs/2509.10616v1), Theorem 1, prove the first correction at fixed $\lambda$. The first theorem of [driven](../results/09-critical-densities-in-high-dimensions/driven.pdf) extends to all orders, starting with
$$
 \rho_c=s+\frac{s(1-s)}{2d}+
 \frac{s(1-s)(2+(1-s)^2)}{4d^2}+O_\lambda(d^{-3}).
$$
* A graph test of the approximation uses $n$ nonsink vertices. With probability $1/(n+1)$ a jump is lost and otherwise resample a uniform nonsink vertex, self included. Drive uniformly, stabilize between additions, and let $N$ be the stationary count. **Proved** by [Junge, Kaufman and Meisel](https://arxiv.org/abs/2604.04747v2), Theorems 1–3. $N/n\to s$ in probability and $(N-sn)/\sqrt{ns(1-s)\log n}\to1$ in probability, with a further Gumbel fluctuation. This result uses the indicated killing rule.

### H2. Changing the sleep rate

Asselah et al., §1.3, model encounters by the range of a walk run up to its first sleep clock. Test the following statements for fixed dimension.

| Limit | Claim | Status |
|---|---|---|
| $\lambda\downarrow0$, $d=1$ | $\rho_c\asymp\sqrt\lambda$ | **Proved** by [Asselah, Rolla and Schapira](https://arxiv.org/abs/1907.12694v1), Theorem 1, at small rates. The displayed lower bound cannot extend to arbitrarily large rates. |
| $\lambda\downarrow0$, $d=2$ | $\rho_c\asymp\lambda\log(1/\lambda)$ | **Proved in the repository**, even $\rho_c\sim\lambda\log(1/\lambda)/\pi$: [planar-sleep](../supplementary/stationary-state/planar-sleep.pdf). The lower bound was known, and Theorem 1.2 of Asselah et al. gave the upper bound with some logarithmic power. |
| $\lambda\downarrow0$, $d\ge3$ | $\rho_c\asymp\lambda$ | **Proved**, even $\rho_c\sim G(0,0)\lambda$. |
| $\lambda\to\infty$, any $d$ | $1-\rho_c\sim1/\lambda$ if one uses the single-walk coefficient | **Disproved.** For $d=1$ the deficit is smaller than every inverse power. In $d=2$ it is $O(1/(\lambda\log\lambda))$. For $d\ge3$ it is asymptotic to $1/(\lambda G(0,0))$. |

Here $G(0,0)$ counts expected visits of discrete simple random walk including time zero. See [Kaufman and Meisel](https://arxiv.org/abs/2512.00720v1), Theorems 1–3 and §1.2. A sharper two-dimensional large-rate test is $1-\rho_c\asymp1/(\lambda\log\lambda)$. The lower bound in Asselah et al., (1.2), has a squared logarithm. **Proved in the repository:** [planar-sleep](../supplementary/stationary-state/planar-sleep.pdf) gives $c/(\lambda\log\lambda)\le1-\rho_c\le(\pi+o(1))/(\lambda\log\lambda)$.

### H3. A stationary active state

Dickman et al., §1 and Problem 2. For each $\rho>\rho_c$ is there exactly one stationary probability law for the time evolution on the whole lattice which is translation invariant and ergodic under translations, has expected count $\rho$ per site and gives positive probability to an active particle at zero? A separate test is local convergence from the Poisson initial law and convergence of the expected active count at zero to that in this state. The word “active” excludes translation-ergodic all-sleeping laws that are trivially invariant at densities up to one. Theorem 8.1 in Rolla concerns the threshold for all-active input. A positive probability of never fixating, or a long lifetime on the torus, would not by itself give existence and uniqueness here.

### H4. Dependence on the initial distribution

Dickman et al., Problem 4, suggest memory of the input in the subcritical final state. For fixed $0<\rho<\rho_c$ compare all-active Bernoulli and Poisson inputs of the same mean. Both stabilize by the universality of the threshold, with final mean $\rho$ by mass conservation (Rolla, Theorems 8.1, 10.1). Test whether the two limiting laws of sleepers differ and whether the Poisson input gives a nonproduct law. A quantitative test suggested also by F2 is preservation of the initial variance **per unit volume in large cubes**, that is,
$$
 \lim_{R\to\infty} R^{-d}\operatorname{Var}\left(\sum_{x\in[1,R]^d}\eta_\infty(x)\right)
 =\operatorname{Var}(\eta_0(0)).
$$
Conservation of the expectation does not give this variance identity. Each microscopic final count is a bit, so the Poisson variance at a site cannot itself be preserved. **Proved in the repository.** [Sleeper-memory](../supplementary/subcritical/sleeper-memory.pdf) proves the variance identity for both inputs in every dimension and at every sleep rate, so the two final laws differ and the Poisson input gives a nonproduct law.

### H5. How late can the origin see activity?

In Problem 5 the authors suggest exponential decay at low density. For all sufficiently small **positive** $\rho$ test whether there is $c>0$ such that for all sufficiently large $t$
$$
 P(\text{some active particle at zero at time }t)\le e^{-ct}.
$$
Also test the same assertion for the larger event that this occurs at some time $u\ge t$. The second interpretation is a tail of the last local activity time. The clock is continuous physical time. **Both exponential predictions are false in general.** Theorem 1.1 of [local-activity](../supplementary/subcritical/local-activity.pdf) gives $P(0\text{ active at }t)\ge\exp(-C\sqrt t)$ on the line at every $\rho>0$. At sufficiently low density in every dimension, $P(0\text{ active at some }u\ge t)\le C\exp(-ct^{d/(d+2)})$. Exponential decay at fixed $d\ge2$ remains open.

[Johnson and Richey](https://arxiv.org/abs/2510.05514v3), Theorem 1.1, give matching stretched exponent $1/2$ bounds for **instruction counts** on the line below criticality from Bernoulli input. The first theorem of [spread](../results/07-subcritical-behavior/spread.pdf), part (ii), bounds the tail for the number of jumps by $C\exp(-c\sqrt k)$ at every subcritical Poisson density in any dimension. [Basu, Ganguly, Hoffman and Richey](https://arxiv.org/abs/1709.09163v1), Theorem 1, bound the total attempts on a subcritical cycle for $\rho<s$. The time questions require distinguishing many simultaneous particles from a single remaining active particle.

### H6. A finite number of particles

Dickman et al., Problem 6. Start with exactly $k\ge1$ active particles at the origin and nothing elsewhere. Let $\tau_k$ be the first time when all are sleeping. A precise large-deviation test at fixed $k,d,\lambda$ is existence of $0<b_k<\infty$ with
$$
 \lim_{t\to\infty} t^{-1}\log P(\tau_k>t)=-b_k.
$$
**Proved in the repository.** Theorems 1 and 2 of [sleep-tail](../supplementary/subcritical/sleep-tail.pdf) give the limit and a large-deviation principle for $\tau_k/t$ at speed $t$ with rate $b_k x$. The rates admit two-sided finite approximations, are nonincreasing in $k$ from $b_1=\lambda$, and tend to zero on the line. For $d\ge3$ and fixed $k$, $b_k=\lambda$ for all small enough $\lambda$. Proposition 5 determines $b_2$ through a hitting-time transform. This fixed-particle limit differs from a large-deviation question as $k\to\infty$.

### H7. Where do the particles stop?

For $d=1$ let $l_k,r_k$ be the leftmost and rightmost final sleepers in H6. Dickman et al., Problem 7, ask about their diameter and displacement. **Proved** by [Hoffman, Johnson and Junge](https://arxiv.org/abs/2406.01731v2), Theorem 1.1 and Propositions 8.7–8.8, with exponentially small probabilities of fixed macroscopic errors,
$$
 k^{-1}(l_k,r_k)\longrightarrow
 \left(-\frac1{2\rho_c},\frac1{2\rho_c}\right)
$$
in probability. The same limit holds for the extrema of the sites ever visited. In higher dimensions the **visited set** is asymptotically a Euclidean ball of volume $k/\rho_c$ by the first theorem in [source](../results/06-point-source-shape/source.pdf). The time evolution of the interval of **currently active** particles is another question in Problem 7. For instance, test whether the maximum span of active particles before $\tau_k$, divided by $k$, also tends to $1/\rho_c$ in probability on the line. Its upper bound follows from the visited interval.

### H8. Critical activity and intervals between visits

Dickman et al., §4.1.3. At $\rho=\rho_c$ test almost sure nonfixation together with $P(\text{activity at zero at some time in }[t,t+h])\to0$ for every fixed $h>0$ as $t\to\infty$. A more literal claim that successive gaps between jump arrivals at zero tend to infinity almost surely on nonfixation is **false**. At any arrival the incoming particle has a uniformly positive chance of making two specified jumps back to zero in the next unit of time without a sleep attempt, independent of other particles' actions. Take successive trials starting at arrivals separated by at least one unit. By the conditional probability bound, on infinitely many trials there are infinitely many successes. This permits increasingly long typical waits when observing from deterministic times. Neither the obstruction nor strict subcritical bounds decide nonfixation at equality.

### H9. What criticality means in a driven box

Drive a cube of side $L$ uniformly, adding a particle after stabilization with losses on exit. Let $\pi_L$ be the stationary law. [Levine and Silvestri](https://arxiv.org/abs/2306.01698v2), Fig. 4 and Conjectures 12, 13, 26, give several distinct tests of self-organization.

* **Proved in the repository.** The stationary count divided by volume tends in probability to $\rho_c$, with an exponential bound in the volume for fixed deviations, by [spread](../results/07-subcritical-behavior/spread.pdf), first theorem, part (i). Hoffman et al., Theorem 1.1 in H7, already identify the limiting mean in one dimension. The point estimates from the two-dimensional picture, about $0.34,0.68,0.91$ for $\lambda=1/4,1,4$ respectively, need separate numerical or rigorous evaluation.
* **Proved in the repository.** For cubes centered about zero, fixed-window laws tend to a translation-invariant limit $\pi$, even along arbitrary exhaustions. See [hyperuniformity](../results/03-hyperuniformity-in-one-dimension/hyperuniformity.pdf), second theorem. Under $\pi$ test $\operatorname{Var}N_{[1,R]^d}=O(R^{d-\epsilon})$ for some $\epsilon>0$. **Proved** for $d=1$ by the first theorem there and **disproved** for $d\ge4$ by [lower](../results/04-hyperuniformity-fails-in-high-dimensions/lower.pdf), second theorem. [Volume](../supplementary/stationary-state/volume.pdf), first theorem, gives matching order $R^d$ for $d\ge5$ and bounds between $c R^4/\log R$ and $C R^4\log R$ in $d=4$. Qualitative $o(R^4)$ remains a separate question. Dimensions two and three remain open. The test samples the wired limit. No interchange with G1's critical approach is implicit.

### H10. Three exponents on a driven interval

On $[1,n]$ use $\sigma\sim\pi_n$ from H9 and independent future stacks. [Hoffman, Johnson, Junge and Meisel](https://arxiv.org/abs/2605.00207v1), Theorem 3, prove $P(X\ge k/2)\ge1/k$ for $1\le k\le n$, where $X$ counts the sites visited by activity in a single central addition. [Johnson, Junge and Meisel](https://arxiv.org/abs/2609.31843v1), Theorems 1.2–1.3 and Conjecture 1.4, sharpen the tail and relate it to two other observables. For central drive take $t_n$ to be the least number of additions for which the expected total variation distance from $\pi_n$, starting conditionally on $\sigma$ and averaging over $\sigma$, is at most $1/4$. The expectation must be outside the distance.

Test existence and equality of
$$
 \alpha=\inf\{a\ge0:P(\lvert N(\sigma)-n\rho_c\rvert>n^a)\to0\},\qquad
 \beta=-\lim\frac{\log P(X\ge k)}{\log k},\qquad
 \gamma=\lim_{n\to\infty}\frac{\log t_n}{\log n}.
$$
For $\beta$ take $n,k\to\infty$ with $1\ll k\ll n$. Test the same $\gamma$ for uniform drive. The original heuristic also suggests extending the power for the tail to macroscopic $k$. Their quoted comparison $0.259(11)$ comes from **stochastic sandpile** data (E2). Their theorems imply $kP(X\ge k)\to\infty$ for $\log n\ll k\ll n$ and $t_n=o(n)$. The first theorem of hyperuniformity gives $\alpha<1/2$. From the worst initial state the mixing time is asymptotic to $\rho_c n$ by [Hoffman et al.](https://arxiv.org/abs/2501.17938v1), Theorem 1.1.
