# Exploring the sandpile from all initial additions

## Extra particles at first visits

Let $V$ be finite and let every particle move according to a substochastic matrix $P$ on $V$ with spectral radius less than one. The missing mass represents killing. Start with a fixed stable configuration $\eta\in\{0,1\}^V$. Add independent Poisson numbers of particles of mean $h$ at each site. A visit means an initial addition or an arrival, and does not count a particle of $\eta$ already in place. At the first visit to $i$, emit an independent Poisson number of particles of mean $w_i$ with independent destinations of law $P_i$. These particles are in addition to the paired topplings. Use independent lists for the ordinary paired moves. Let $D_i$ count individual ordinary jumps from $i$, let $M_i=\mathbb E D_i$ and let $\theta_i$ be the probability of a visit.

One can cap the ordinary jumps from each site at an even number and all extra particle counts at integers. For a given number of arrivals the departures from each site are then specified by increasing lists of instructions, including the extra emissions at the first arrival. This gives the usual least action property, by comparing the first departure beyond a second, completed history at a site. Removing the caps is valid by dominance by the ordinary sandpile with all extra particles sent at the start. The latter has moments of all orders in a finite set by continuing each particle along its walk to the sink. In particular all derivatives with respect to the Poisson rates can be calculated as means of differences under one further particle, also at a zero rate on the right. For limits of differentiated expectations use the same domination with an extra particle.

Let $F$ be an indicator of an increasing event in the counts of visits and jumps or a nonnegative increasing function of those counts with at most polynomial growth. Let $F_1,F_2$ be independent copies. Then
$$
\frac12\mathbb E|F_1-F_2|\leq h\partial_h\mathbb E F+
\sum_i (M_i+w_i\theta_i)\partial_{w_i}\mathbb E F. \tag{1}
$$
Use the metric version of the inequality of O'Donnell, Saks, Schramm and Servedio, Theorem 3.1 in arXiv:cs/0508071, with absolute value as the metric. Query the initial counts, then visit sites by legal stabilization, querying the extra particles at a site only if it receives a visit and each destination of an ordinary move only when the move occurs. With caps, represent each Poisson number of extra particles by independent Poisson counts with intensities $w_iP_{ij}$ to each destination $j$. Truncate the individual counts to make the input spaces finite. For an increasing real function $f$ of a Poisson count $N$ of mean $s$, its contribution to half the resampling distance is bounded by $s\mathbb E(f(N+1)-f(N))$. Indeed for the step at $k+1$ the left hand side equals $\Pr(N>k)\Pr(N\leq k)$, at most $\operatorname{Cov}(N,\mathbf1_{\{N>k\}})=s\Pr(N=k)$. Apply this to the compositions with truncation, using the derivative of the truncated expectation. These terms give the two Poisson terms of (1), since the respective probabilities of a query are one and $\theta_i$.

For a fixed ordinary jump index at $i$, resample its destination to an independent $j$ of law $P_i$. The positive part of the change in $F$ is bounded by its increase on giving an additional particle at $j$ at the first visit to $i$. Indeed, if the specified jump is used, then the histories can agree up to this jump, holding back the new particle. Use it to supply the resampled arrival and hold back the original destination. If the jump is unused, then the resampling has no effect. In the finite truncation, take the extra test particle outside the truncation, then pass to the limit. By symmetry of the two versions the mean positive change equals half the mean absolute change. The bound after averaging over $j$ is $\partial_{w_i}\mathbb E F$ in the limit, independent of the ordinary jump index. The sum of their query probabilities is $M_i$. All limiting bounds follow by the domination above. This proves (1).

For the event of a visit to $x$, the left hand side of (1) is $\theta_x(1-\theta_x)$. For $F=D_x$ the left hand side is at least $(1-\theta_x)M_x$. In both cases, along a curve $w(h)$ satisfying
$$
h\,dw_i/dh=M_i+w_i\theta_i
$$
the right hand side of (1) is $h$ times the full derivative. For finite $V$ the right hand side after division by $h$ extends smoothly to zero, since $M_i$ and $\theta_i$ vanish there for every fixed $w$. Consequently $\theta_i/(h(1-\theta_i))$ and $M_i/(h(1-\theta_i))$ are nondecreasing along this curve for $h>0$. The limits as $h$ decreases to zero are the sums over all individual starting sites of the visit probabilities and the expected jump counts respectively with parameters $w(0)$. Moreover
$$
w_i(h)-w_i(0)\leq\frac{M_i(h)+w_i(h)\theta_i(h)}{1-\theta_i(h)} .
$$
The last estimate follows by integrating from zero with both monotone ratios bounded by their terminal values.

## Many individual starting sites reaching the same target

Use the same extra particles and ordinary lists for the avalanche from each individual starting site. Let $B_x$ be the number of starts whose avalanche visits $x$. Define $a_n=\Pr(B_x\geq n)$ for the given extra rates. By Theorem 3.2 of the same source, applied with its first argument the visit to $x$ from all additions of rate $h$, and its second argument the event $B_x\geq n$,
$$
(1-e^{-hn}-\theta_x)a_n \leq \sum_i(M_i+w_i\theta_i)\partial_{w_i} a_n. \tag{2}
$$
Here the two-function distance difference is twice the covariance. Given at least $n$ successful starts, the conditional probability that the additions include one is at least $1-e^{-hn}$, and each such start suffices. The event for $B_x$ is independent of the initial additions. The comparison after changing an instruction works simultaneously for all individual starts. In particular it bounds a positive change of the threshold indicator, with the same additional particle in all trials whose lists require it.

If a family of stable configurations satisfies $M_i+\theta_i\leq C h$ for every $i$, for all $0<h\leq h_0$ and all common $w_i=t$ in an interval $[0,b]$ with $b>0$, then (2) yields $\Pr_{t=0}(B_x\geq n)\leq C_1 e^{-c_1 n}$ uniformly. Take $h=1/n$ for $n$ sufficiently large that $h\leq h_0$ and $C/n\leq (1-e^{-1})/2$. Integrate $a_n'(t)\geq n(1-e^{-1})a_n(t)/(2C(1+b))$ on this interval, and use $a_n(b)\leq1$.

The stationary random configuration from a preliminary stabilization is a different setting. Conditioning on it gives the inequalities, with the *conditional* mean jump and visit probabilities on the right. An annealed upper bound cannot be substituted in this product without a separate comparison. Also $B_x$ counts starting sites. The volume of the set visited by a single avalanche has the same spatially averaged first moment, but the same need not hold for higher moments.

