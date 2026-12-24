# d4-diffusive: checks of the text

These reports are by AI models. No person has checked the proof. Theorem 1 and the further conclusions of the text have a Lean proof, in `lean/divisible-d4`.

[d4-diffusive.tex](d4-diffusive.tex): source that was checked `b1c9a1acbad0d726033f7dbf76aa9a243fa17a93270ba2392fb979be5f198791`, file here `01d829ed6b081bf11934d2155ea77b84b97beb85f92c22d185d0a368686a724c`. Line numbers in the reports refer to the source.

The file here differs from that source by three comment lines at the top, the label at the top of each page, the notice on page 1, the section "Provenance of this text", the document data, and the bibliography entry for Bou-Rabee and Panagiotis, which now names arXiv:2609.02829. No statement and no proof is changed.

Later change: the section "Provenance of this text" said that there is no Lean proof of the text. It now says that Theorem 1 and the further conclusions have a Lean proof, in `lean/divisible-d4`, and which two remarks are not stated there. The readers of the text have not seen the Lean proof.

Below, BP is that paper. The reports were written against the source submitted to arXiv; the numbers of the statements, problems and sections that the text cites were compared with version 1 and agree. Names of files that are not posted are replaced by plain words, one sentence about an unposted note is left out and marked, and the table of local file paths at the end of the second report is left out. Nothing else is changed in the wording of the reports.

---

## First part: the check of the writing agent (GPT-6.3 Astra), 20 December 2026

I checked the argument in the text from the discrete update through the law of the full centered field. All equation and result numbers below refer to that proof. BP denotes the supplied arXiv submission of Bou-Rabee and Panagiotis. This is my own mathematical check. Numerical checks are reported separately at the end.

### What has to follow

BP Problem 1.5 uses the mass sent to *one* neighbor, the time $\lfloor TN^2\rfloor$ and the field constant on $N^{-1}(x+[0,1)^4)$. I checked both supplied versions of the question. In particular it allows tests of nonzero integral. A result modulo constants would miss part of the question. The arguments through Section 8 give the claimed law on all tests, and BP Proposition 5.6 supplies tightness. Section 9 gives another route to the topology and checks two stronger features of the law. For this revision I checked the proof again, including the new Section 10. An accompanying note of mine, not posted, gives the verbatim comparison, a dependency list with exact locators, and a second derivation of the source in Proposition 8.

| Step checked | What is used later |
|---|---|
| Section 2 | Exact scenery law and joint Gaussian limits, including the pinned part |
| Section 3 | Summability of Green interactions, and finite local energy of $D_b$ |
| Section 4 | Lost payoff at the barrier and a second moment bound after subtracting $m$ |
| Section 5 | Values on the support of $D_b$, uniqueness and comparison |
| Section 6 | Concentration and normalization of total charge at fixed external height |
| Section 7 | Identification at a random height and at an exact time |
| Section 8 | Both cutoff limits, removal of the lattice factor, and expectation centering |
| Section 9 | Joint law with white noise, exclusion of Gaussianity, and the time estimate |
| Section 10 | Comparison with BP Theorem 5.1 and Propositions 5.5–5.7 |

### A. The Gaussian representation

#### *Sign, normalization and pinning.*

Taking the first step of a walk proves $S_{j+1}Y-Y=\max(0,(P-I)Y+P(S_jY-Y))$. At $j=0$ the difference vanishes. This confirms the sign in (2.5), also obtained by taking expectations in the stopped martingale $$Y(X_j^{\rm rw})-Y(X_0^{\rm rw})-\sum_{i<j}(P-I)Y(X_i^{\rm rw}).$$ Every horizon is finite. For each fixed environment the deterministic recursion computes the supremum, so access to the decomposition of the environment when constructing a lower bound is legitimate.

I independently evaluated the scale integral. Put $s=\sin(\theta/2)$. The two periodized inverse powers are $S_2=1/(4s^2)$ and $S_4=(3-2s^2)/(48s^4)$, so $4(S_4+S_2/6)=1/(4s^4)=(1-\lambda)^{-2}$. Omitting the $t^2$ term of (2.1) would change the lattice law. The finite sine product giving $S_2$ has no zero for $0<\theta\le\pi$. Each term after twice differentiating its log absolute value is dominated by $C/(\theta+2\pi j)^2$ because the sine argument lies in $[-\pi/2,\pi/2]$. The Fourier coefficients of the periodization vanish for $|k|>R_\chi t$. Each cosine is a polynomial in $\lambda$ of degree $k$, hence its inverse transform is supported within $k$ steps. The full multiplier in (2.1) is nonnegative, which suffices for independent Gaussian increments in disjoint scale intervals. The small-$t$ constant Fourier mode gives an integrable $O(t)$ covariance density relative to $\,\mathrm dt/t$.

At low frequency $1-\lambda=|\xi|^2/8+O(|\xi|^4)$ and $\theta=|\xi|/2+O(|\xi|^3)$. The large-$t$ normalization in dimension four is $$\frac{4\nu_*^2}{(2\pi)^4 I_4}\,(2\pi^2)\,16 I_4
         =8\nu_*^2/\pi^2=1 .$$ The inverse Fourier error of order $t^{-2}$ is uniform in position by the integrable error in the variable $t\xi$. Thus the clock is $n=\log N+c_*+O(N^{-2})$. The unpinned integral over large scales need not converge. Subtracting the value at the origin before taking that integral gives variance bounded by $C\int_N^\infty\min(1,|x|^2/t^2)\,\mathrm dt/t$. The subtraction vanishes under $P-I$. For the resulting scenery the spectral densities integrated up to any finite upper scale are bounded by $\nu_*^2$ and converge almost everywhere to $\nu_*^2$. This excludes any missing zero-frequency mass. Gaussianity then gives independence over sites.

#### *Joint convergence.*

At bounded variance time $k$ the spatial mesh becomes arbitrarily fine compared to the current range. The metric estimate for the interpolated Gaussian process gives a bound $C2^{-j}$ on neighboring variances at grid mesh $2^{-j}$. Even with five parameters, the grid failure bounds $C2^{5j}\exp(-c2^{j/2})$ at threshold $2^{-j/4}$ are summable. Successive grid ancestors of two points separated by at most $2^{-j}$ can be joined at that level by a bounded number of edges. Thus the grid bounds give a common modulus and tightness. On tests, the remaining variance is $O(e^{-4k})$ because in a unit interval of variance each point correlates with at most $C N^4 e^{-4k}$ sites. That bound also holds for the last fractional interval by $1+\tau(n-k)\asymp e^{n-k}$. This verifies joint convergence with the distribution $\mathcal X$ without any pointwise value at infinite variance. The pinned part has variance $O(\log(2+|x|))$ in continuum coordinates. Summing Gaussian tails over unit cubes at levels $u\log(2+|x|)$ is valid for large $u$, giving precisely the polynomial bound on $e^{2F}$ needed in Section 8.

### B. The powers of the variance clock

#### *One site.*

For $a=2-3\log(n)/(4n)$ I computed the normalization directly from the squared drift, obtaining $$N^2e^{-a^2n/2}n^{-3/2}
     =\exp\big(2\log N-2n-9(\log n)^2/(32n)\big).$$ On the event under the line, the density of $h_n-m=u$ is $e^{-au-a^2n/2}k_n(b,b-u)$ for $u\le b$. The killed density times $n^{3/2}$ tends to $\sqrt{2/\pi}\,b(b-u)$ on bounded intervals. This yields a positive $N^{-2}$ lower bound even when the endpoint is restricted to $[1/2,3/4]$ at $b=1$. To check (3.3), differentiate the image Gaussian $e^{-(2b-u)^2/(2n)}/\sqrt{2\pi n}$ in $b$. The derivative is $O(n^{-3/2})$ there, and the full killed density vanishes at $u=b$, so the moving endpoint creates no jump.

#### *Two sites.*

For $0<|y|\le R_\chi N$ put $l=V(|y|/R_\chi)$ and $k=n-l$. Increments are independent after $k$, since the covariance support condition holds on that entire interval except possibly its first instant. Earlier differences $Z=h_k(y)-h_k(0)$ have variance at most a constant, by integrating $C|y|^2/t^2$ for $t\ge\max(1,|y|/R_\chi)$ and the small-scale density for the rest. With gap $d$ at the first site and $d-Z$ at the second, both nonnegative, I get the exponential part of the bound as $$e^{-a^2 k/2-a(b-d)}
       e^{-a^2l/2-ad}e^{-a^2l/2-a(d-Z)}
    =e^{-a^2(n+l)/2-ab-ad+aZ}.$$ Thus there is still exponential decay in $d$. Weighting by $e^{\pm3Z}$ shifts the Brownian path by a uniformly bounded amount because the covariance with each prefix is bounded. Applying the killed density at the shifted upper boundary gives the factor $(1+k)^{-3/2}$. This does not use independence of the difference from the first path.

The lattice volume, Green weight, and two endpoints together give, on the unit $l$-shell, an upper bound $$C N^2 e^{2l}e^{-a^2(n+l)/2}(1+k)^{-3/2}(1+l)^{-3}
   \le C(1+\min(k,l))^{-3/2}.$$ I checked both halves separately using $n^{l/n}\le1+l$ for $l\le n/2$, and $n^{l/n}\le n$ for $l\ge n/2$. Small $k$ represents macroscopic distances. Small $l$ represents bounded lattice distances. Neither end can be dropped. The diagonal is covered by the single-site bound. The region beyond $R_\chi N$ uses independence, with a Gaussian tail when summing over unbounded distances. These facts justify both (3.7) and (3.8), where the supremum in (3.8) is *outside* the large-$N$ limsup.

#### *Continuum energy.*

The exponential martingale with parameter 2 changes the gap into driftless Brownian motion. Killing it at zero preserves its mean $b$. In the product of two densities, stop the calculation at separation time $q=k\wedge\log^+(R_\chi/|x-y|)$, since later increments are independent. Tilting at one point leaves a factor $e^{2q+2b-2d+2Z}$ with the same bounded-variance difference. Thus the product expectation is at most $C_b e^{2q}(1+q)^{-3/2}$. After inserting the Newtonian weight the integral at separation $r\downarrow0$ is bounded by a constant times $$\int_0^{1/2}\frac{\,\mathrm dr}{r(1+\log(1/r))^{3/2}} .$$ This is finite. The $L^2$ martingale bound retains the mean in the limit. Truncating the singular kernel permits passage to the limiting energy. Simultaneous order of the measures is needed only for a countable sequence of barriers and follows before the limit.

### C. Accessibility and adapted stopping

#### *The curved boundary.*

I checked the full power $k^{-3/2}$ in (4.4). A direct union bound over individual sites at an early scale would overcount. On a time interval of length $k$ the survival bound for a logarithmic curve is obtained by stopping the gap. Its expected surviving gap is at most $d+\int_0^\infty C(1+d+\log(1+r))(1+r)^{-3/2}\,\mathrm dr=O(1+d)$. Bounding the remaining half by a constant boundary then costs $O(k^{-1/2})$. The first and reversed last thirds each contribute a survival factor and the middle contributes the free density. The reversed constraint is valid by symmetry of the Brownian transition density with intermediate times in reverse order. The curve increments in either direction are at most $4\log(1+r)$ over a separation $r$.

The cube argument requires a simultaneous bound on this event and the oscillations. An unconditional Gaussian tail followed by Cauchy--Schwarz would lose the required power. I checked the edge estimates in (4.7) in the coordinates $x/\ell$ and $v=e^{2(s-k')}$. A spatial edge of rescaled length $2^{-i}$ has square-root variance rate at most $C2^{-i}e^{s-k'}$, whose integral is at most $C2^{-i}$. A time edge of length $2^{-2i}$ in $v$ can be very long in $s$. Here it is important to integrate the covariance directly. For a difference at fixed sites it is minus half the variance rate up to the time of the covariance test. This gives the bound without a factor $\sqrt k$. The exponential parameter $c z2^{3i/2}$ against a threshold $c' z2^{-i/2}$ costs $\exp(-c''z^2 2^i)$ after choosing $c$ small and $z$ large. The enlarged boundary incurs only a polynomial in $1+B+z2^{i/2}$, so $O(2^{6i})$ edges can be summed. This verifies the joint tilt bound.

Independence of the full walk from the environment permits the use of expected numbers of visited cubes. Multiplying (4.4) by $C_Te^{2k}$ leaves a summable bound, because $\min(k,n-k)$ has power $-4a$ and $a\ge3/2$. To check (4.2), keep $B$ fixed, put $H=e^{(b-B)/4}-1$, and condition on the unit interval containing the crossing. On the tilted endpoint event the factor for undoing the tilt is at most $e^{-a^2n/2+aL}$. After multiplying by $O_T(N^2)$ sites, the sum in (4.9) is at most $$C_{B,L,T}\sum_{j\ge H-2}
           (1+\log(1+j))^C(1+j)^{-3/2}$$ for large $H$. Take $b\to\infty$ first and then $B\to\infty$. This handles every visit of the original walk, hence also sites selected by any rule using the full scenery.

#### *Lower bound.*

The first moment of the visit count is bounded below and its second moment bounded above by (3.4) with the walk kernel summed once. The second moment counts repeated visits as well. For the stage construction, if $r=Ne^{-4k}$ and $J=\lfloor e^k\rfloor$, the time gap divided by $r^2$ grows at least as $c_T e^{(7-\log2)k}$. The close-start error is bounded by $C_T(k+R_\chi+1)^4e^{(2-2(7-\log2))k}$, exponentially small. Independence of actual fine fields is used only conditional on a separated walk. In the independent copies, the trials are independent before imposing separation, since the starting positions disappear by stationarity. The selected site depends on the fine fields and walk, so its independent missing coarse part has variance $O(k)$. No separation test or prediction of the future walk occurs in the implemented rule. Reaching stage $k$ requires failure of stage $k-1$, regardless of dependence between stages. The contribution of default is at most $C(1+n)^2e^{-c\lfloor\log(N/r_0)/4\rfloor}$ by Cauchy--Schwarz. These checks give (4.10), including bounded second moments for the subsequent time-extension argument.

### D. Solving and comparing the heat equations

Lebesgue-almost-everywhere values alone do not specify a source involving $D_b$. I checked (5.1) on a common full set for both Lebesgue measure and the weighted reference measure. The local part follows by integrating the Newtonian kernel in both variables. The far part uses Gaussian tails. Even when two measures are compared, their sum has finite local energy, by applying Cauchy--Schwarz in the time and space integral formed with two half-time heat kernels. Thus the two representatives can be compared there.

In the delayed equation the densities are bounded by one after absorbing the polynomial into the reference measure. I checked the $p=1$ endpoint of Axler 9.42 separately. Diagonal convergence against a countable dense family of $L^1$ tests extends by boundedness to all such tests. The limiting functional on indicators in each finite box is countably additive by $L^1$ convergence of disjoint sums, and is dominated by the reference measure. Radon--Nikodym gives the same density on overlaps by uniqueness. For each $t,x$ on the specified set the uncut heat kernel is an $L^1$ test on the product space. Weak-star compactness applies on every finite time interval, and the integral over the omitted time interval tends to zero. This proves pointwise convergence of the delayed potentials along the selected subsequence. Dominated convergence in the source identifies a solution. The same test argument applies to nonlinearities converging locally uniformly in their value variable.

For uniqueness I checked the trace of the spatial smoothing in (5.4). If $w$ is the difference of the potentials, the contribution from ages $0<r<h$ in the weighted absolute difference is at most $$C\int_0^h ((\mathsf p_{r+2\epsilon}+\mathsf p_r)*\mu')(y)\,\mathrm dr .$$ The $2\epsilon$ comes from smoothing $w$ and from testing against the smoothed source. By (5.1) this vanishes in the order $\epsilon\downarrow0$ and then $h\downarrow0$. On the older part uniform gradient bounds on compacts and polynomial growth suffice. Thus the signed source can be multiplied by the limiting positive-part derivative at its own typical points. The density order used to obtain (5.3) is simultaneous at all heights by a countable dense set and continuity. Testing the resulting subsolution against a backward heat potential has no boundary term at zero, and a spatial cutoff contributes polynomial mass times a Gaussian tail. The order first obtained in Lebesgue measure then follows at the reference measure by (5.4) and time continuity. This closes both uniqueness and the subsequence argument for stability.

### E. The finite sites and the reaction coefficient

#### *Local problem.*

The Fourier multiplier of $G$ is at least $1/2$ and integrable over the four-dimensional Fourier cube. Hence $G_Q$ is positive definite also for sets of just one parity. The inequality $q_Q(H)(x)\le H(x)_+$ follows at a contact because the diagonal includes the time-zero visit. I checked the claim of monotonicity only for the *total*. The potential is ordered by the minimum principle, and the last-exit probabilities $e_Q$ obey $G_Q e_Q=1$. The sum of separate potentials gives a majorant on a union. These facts imply (6.3) even though individual charges can decrease when a different reward is increased.

I also verified the Lipschitz and order bounds by a separate argument. On the region with contact equations on $I$ and zero charges off $I$, the total is $\langle G_I^{-1}\mathbf 1,H_I\rangle$. The last-visit identity puts every coefficient in $[0,1]$. These regions are finitely many closed polyhedra, and the formulas agree on their overlaps by uniqueness. Integrating the slopes over the pieces of a line segment proves both bounds. This calculation works on any common subset of the cube, including the random subset used for (7.7).

#### *Early paths in a cube.*

In (6.5) the tag must have positive payoff for either charge to be nonzero. The tag path is unchanged. The variance of the difference of any other prefix from it is $O_M(e^{-2L})$, but this alone cannot compensate the factor $N^2$. After tilting at the tag, an edge of variance $O_M(e^{-2L}2^{-i})$ shifts the whole tag path under the second tilt by $O_M(\epsilon2^{-i/4})$, since the covariance is at most half the edge variance. Therefore the event with that edge large retains the factor $n^{-3/2}$ from survival and ending in a bounded interval. Summing $O(2^i)\exp(-c_M\epsilon^2 e^{2L}2^{i/2})$ gives a vanishing coefficient. On the remaining event, changing a relevant barrier indicator requires an original path with maximum within $\epsilon$ of $b$ and original endpoint at least $m-d-\epsilon$. This costs $O(\epsilon N^{-2})$ by (3.3) without conditioning on the tag. The endpoint change at fixed indicator costs $O_M(\epsilon)$ times the tag probability by (6.2). This verifies the successive limits $N\to\infty$, $L\to\infty$, $\epsilon\downarrow0$.

#### *Independent calculation of (6.7).*

With $\alpha=b+ak-h_k(x)$, $z=b+d$, $u=z-r$, $v=n-k-L$, the factor from the drifted transition to gap $r$ is $$N^2 e^{-a^2 v/2+a(r-\alpha)} k_v(\alpha,r).$$ As $N\to\infty$ the leading expression is $$\sqrt{2/\pi}\,e^{-2c_*}\,
 \alpha e^{2h_k(x)-2k}\ e^{2d}\ e^{2L}(z-u)e^{-2u}.$$ This reproduces the density and the coefficient separately. There is a useful independent one-site check valid for every $L>0$. In (6.6) write the last gap as $w$. The final payoff is $(z-w)_+$, the conditional density is $e^{2(w-r)-2L}k_L(r,w)$, and $q=H/G(0,0)$. Integrating first in $r$ uses $\int_0^\infty r k_L(r,w)\,\mathrm dr=w$, the stopped Brownian first moment. The result is $$J_{1,L}(z)=\frac{\sqrt{2/\pi}\,e^{-2c_*}}{4G(0,0)}
            \big(z-1+(z+1)e^{-2z}\big)\quad(z>0).$$ This agrees with direct calculation using only the endpoint and confirms the factor $e^{2d}$. The one-site coefficient grows without bound. Replacing all cubes by isolated sites would invalidate the subsequent upper estimate.

#### *Existence and averaging.*

At $k=0$ the common prefactor $b e^{2d}$ is strictly positive. The original means differ from the limiting expression for the replaced means by an error with vanishing limsup as $L\to\infty$. Comparing any two large $L$'s through the same original means gives the Cauchy criterion. The bound on support probabilities times (6.3) gives local Lipschitz control uniform in $M$ for (6.8). Monotonicity in $z$ comes from (6.6), while monotonicity under dyadic doubling in $M$ comes from partitioning the actual cube in (6.8).

Given the paths through $k$, conditional covariances of separated cubes are zero. For the remaining pairs, positivity permits bounding covariance by the product moment. Weighting the sum in (3.4) by $O((e^{-k}+(1+M)/N)^2)$ thus bounds the expected conditional variance after spatial testing. For fixed $M$ it tends to zero in the successive limits $N\to\infty$, $k\to\infty$. The residue-class Riemann sums have no threshold discontinuity on a set of positive volume, by the Brownian maximum law and Fubini. This proves joint identification, including with the endpoint field on tests by its $O(e^{-4k})$ tail variance.

### F. Recovering the time-dependent source

This was the main place where I looked for a hidden assumption of independence between the reward and the continuation value. For $H\ge0$ the values increase in time, so $\rho_0=H$ and $\rho_i=(H-Pv_{i-1})_+$ decrease. In (7.2) the $i=0$ term equals the current charge. Since $H^{L+1}\ge\mathbf 1_E$, the time-space measures have the pathwise bound $$\gamma_N\le C
  \left(N^{-2}\sum_{0\le i\le TN^2}\delta_{i/N^2}\right)
          \otimes\omega_N .$$ The candidate limit has no time atoms, including at the two endpoints. For the almost sure representation one can include all interpolated Gaussian scale paths extended constantly at their right endpoints. Thus reconstructing the discrete variables at each $N$ preserves all the required joint laws.

#### *Ages at least $\delta N^2$.*

The local limit theorem gives the multiplier $1+(-1)^{i+\sum(x_\alpha-y_\alpha)}$. For each $y$, the variation of $\mathsf p_{i/N^2}((x-y)/N)\rho_{j-i}(y)$ on these ages is at most $C_{\delta,T}\rho_0(y)$. Summing the alternating part costs at most $C_{\delta,T}N^{-4}\sum_y\rho_0(y)$ on a compact, of order $N^{-2}$ times a tight local mass. For the remaining part the rescaled kernel is uniformly continuous away from zero age. The displayed domination controls a moving time boundary of width $h$ by $O(h+N^{-2})$ times a tight mass. The unbounded spatial tails go to zero uniformly in probability since the expected mass of $\omega_N$ per unit volume is bounded and the tail weight is Gaussian. This justifies uniform convergence in probability in (7.4).

#### *Shorter ages.*

The total to be controlled is the average $N^{-4}\sum_{j,x}\mathbf 1_{E_x}|e_j(x)|$ over a compact away from the initial time. The factors in the following list include the normalization. First fix $\delta,M,h$ and let $N$ grow.

| Origin of error | Bound in expectation |
|---|---|
| Ages $i\le h$, freezing the charges in time | $O_h(N^{-2})$ since telescoping costs at most $iH(y)$ at each site |
| Ages $i\le h$, dropping sites outside the cube | $O((h+1)^2/M)$ in the limsup by the boundary fraction |
| $h<i<\delta N^2$, actual sum | $C N^2\sum_y\P(E_0 E_y)\sum_{h<i<\delta N^2}p_i(0,y)$ |
| $i>h$, Green sum inside the cube | $C N^2\sum_{|y|\le2M}\P(E_0 E_y)\sum_{i>h}p_i(0,y)$ |

Here $E_0 E_y$ denotes intersection. The factor $N^2$ in the last two entries comes from $O(N^6)$ choices of the first space-time point. Use (3.7) and (3.8) and send $M\to\infty$, then $h\to\infty$, then $\delta\downarrow0$. In particular the Green matrix counts returns after paths leave the cube. Only endpoints were restricted. The resulting average estimate is exactly (7.5).

#### *From the average estimate to the equation.*

On a cube, restrict to the common possible support $\{x:E_x\}$. At each such site the equality defining $e_j$ and the inequalities in (7.2) give the complementarity problem with demand $H-B_{N,\delta}-e_j$. For any constant $c\ge0$, $((z)_+-c)_+=(z-c)_+$. This proves that freezing $B_\delta$ and $f$ as in (7.6) produces the charged problem of Section 6 at the shifted height. The total is Lipschitz in the sum of the absolute errors. The sign of $e_j$ is immaterial because taking a positive part is itself a contraction.

The new height is random. On a compact it is continuous at fixed $\delta$ and is bounded above strictly below $L$. Choose rational interpolation levels bracketing its range on each realized compact. All rational levels and dyadic $M$'s were included jointly. The mesh error is bounded by the mesh times the normalized active count. This needs no independence from the height. It gives (7.8) at fixed $\delta,M$. The bound $J_M\le J_1$ for dyadic $M$ and the upper bound on the height permit $M\to\infty$ and then $\delta\downarrow0$. The heat potential is finite at $D_b$-typical points by (3.9) and (7.3). Equation (7.5) identifies the measure in that order of limits. Uniqueness in Lemma 6 makes it a function of the specified data.

I rederived this passage in part 2B of that note, using a different approximation at the random height. Almost surely all rational rectangle boundaries have zero limiting mass for the measures $\,\mathrm dt\,D_b$ by (3.9). On each rectangle bracket the random height by two rational levels and a nonnegative test by its infimum and supremum. Move all charges to their cube corner first. The two sums bound the desired one by monotonicity of the *total*. Their limits are available simultaneously on one event, so the levels can be selected after seeing the realization. Uniform continuity at fixed $\delta,M$ squeezes the limits to (7.8). Taking the expectation of the absolute error capped at one then needs only convergence in probability in (7.4). The remaining expected error is bounded by (7.5) times the test supremum. This avoids both an independence assumption and a uniform-in-height law of large numbers.

Finally, against a smooth spatial test at exactly time $j/N^2$, the discrete kernel is $P^{j-i}\varphi_N$ on source time $i/N^2$. The normalized cell average $\varphi_N$ is essential because the factor $N^{-4}$ is already in $\gamma_N$. The walk displacement bound makes this kernel continuous in the limit even at age zero. Therefore this step yields the desired time slice, without any differentiation of a time-integrated limit.

### G. Removing the barrier and the default

#### *Why the microscopic constant is finite and positive.*

At $A=f=0$, $\mathbb E\gamma_b$ is homogeneous in space. Thus its expected mass through time one in a unit cube equals the expected time-one value integrated over that cube. This expectation is bounded independently of $b$ by (4.1) and is positive at $b=1$ by the visit-count lower bound. If $J(1)=0$ the reaction at $b=1$ would vanish identically, so $J_\infty>0$.

I checked that the test measure used for the other inequality may depend on the environment. Finite energy permits restricting $D_1$ in a unit cube to a subset of positive expected mass where its potential is bounded by $L$. For a point outside the closure of that set, its nearest point in the closure is at distance from every retained source at most twice the original distance. The potential of the restriction is therefore bounded by $4L$ globally, with the zero measure handled separately. Integrating the heat potential against the restriction now costs at most a deterministic constant times a Gaussian-weighted sum of source masses, bounded in expectation by (8.2). This is valid without independence. On $\{v_b\le M\}$ the density relative to $D_b$ is at least $e^{-2M}J(b-M)$. If $J$ grew without bound, (8.3) would imply $M\mathbb E\mu(Q)\le C$ for every $M>0$. This proves (8.1) without assuming the untruncated equation has a solution.

#### *Order of the limits.*

First $b,A$ are fixed. Clipping the independent $F_N$ at $B$ makes the conditional shift bounded. The walk error is at most the expected excess of $\max_{\mathcal R_j}|F_N|$ above $B$, uniformly integrable by (2.8). The continuum side is controlled by a polynomial multiple of $D_b$. Next let $b$ increase at fixed $A$. The probability of discarding a positive payoff is negligible by (4.2) and the same control of the pinned part. The required payoff error follows by the second moment of the maximum. For the equation, first freeze the measure at $D_{b_0}$ for a lower bound and pass to $J_\infty$ in the coefficient. Then let $b_0$ increase. The upper bound uses $J_\infty$ from the beginning. This never replaces $D_b$ by an unverified locally finite limit. To check the shift, if $w=w_{b,A+c_0}$ with $e^{2c_0}=J_\infty$, the variable $w+A+c_0$ starts at zero and its reaction is $J_\infty\exp(2(A+F-(w+A+c_0)))$. This verifies the plus sign in (8.5).

Finally one can wait until the last instant on paths receiving the default, since continuation always offers at least that payoff. Appending another $l=\lfloor\delta N^2\rfloor$ steps there costs the positive deficit in (8.7). Dropping the default indicator is allowed after taking the positive part. The walk at the original terminal time is then unconditioned, so (4.10) applies to the continuation with the growth bound for the pinned field. The error is at most $C_{\delta,T,K}/A$ locally. Concavity bounds the expected time increment by $C_T\delta$ using only the bounded difference of the means at $j$ and $\lfloor j/2\rfloor$. Thus $A$ must go to infinity *before* $\delta$ goes to zero. The decreasing continuum limit has locally integrable negative part by the uniform lower bound in expectation on nonnegative tests. This establishes the existence asserted in (1.4).

#### *Centering and topology.*

Equation (4.10) bounds the centered stopping term in second moment locally. For $h_n$ this assertion is needed only on tests and follows by (2.7). Consequently convergence of expectations is valid on all tests. The lattice mean is constant, so one test of integral one identifies its limit and all others confirm that $\mathbb EW(T)$ is spatially constant. Subtracting this full mean cancels $c_0$ and leaves (1.1). Tightness applies because the scenery is i.i.d. of finite positive variance, the cell convention is the same, and $s>0$. Smooth tests determine measures on each separable Hilbert space in the question. Taking $N=\sqrt j$ gives $\log n=\log\log j-\log2+o(1)$ and hence (1.5). The increment conclusion uses convergence of the additive remainder, stronger than first-order logarithmic growth, to evaluate both fixed-ratio secants before shrinking the ratio to one.

### H. Additional law and time assertions

#### *Common white noise.*

The coefficient of the discrete Laplacian is $1/8$ from the one-step covariance $I/4$. For each compact smooth test, applying the discrete Laplacian to its cell averages gives a uniform $O(N^{-2})$ Taylor error after the factor $N^2$. Testing that error against $Y_N$ costs $O(N^{-2}\sqrt{\log N})$ in expectation. For a separate spectral check, away from frequency zero $$\int_0^\infty t^4\widehat\kappa(t\xi)\frac{\,\mathrm dt}t
  =64\nu_*^2|\xi|^{-4}.$$ Thus the two applications of $\Delta/(8\nu_*)$ in the covariance give one. The direct joint argument (9.2) treats the origin as well.

For the gradient check, let $\alpha$ be the starting cell masses and $\beta$ the stopping distribution summed with those masses. The pre-stop occupation $g$ satisfies $Pg=g-\alpha+\beta$ by shifting its time sum one step. This includes the case of immediate stopping. The gradient of a tested odometer in $L^2(\mathbb R^4)$ is $\nu N^2 g^{(N)}$ on each affine piece, so its squared norm is $\nu^2\sum g^2$, with no remaining factor of $N$. The energy identity gives $$\sum_{i=1}^4\sum_y(g(y+e_i)-g(y))^2
     =8\langle g,\alpha-\beta\rangle
     \le 8\|g\|_\infty\|\alpha\|_1=O(N^{-2}).$$ For a shift of magnitude $r$ in one coordinate, the $L^2$ change in the gradient is at most $C(r+\sqrt{r/N})$, by writing $r$ as whole steps plus a fraction of a step. Together with the spatial tails this proves uniform approximation by finitely many coordinates of the noise. [A sentence about an unposted note is left out here.] The argument here uses only the displayed identity, the walk bound and the stopping representation.

Conditional on the first $m$ noise coordinates the remaining function still depends on only finitely many Gaussian directions for fixed $N$. Conditional Poincaré thus gives (9.3). At each $m$, centering and the common Lipschitz bound prevent drift by additive constants in the conditional means. The resulting $L^2$ compactness of the tested values is essential. Convergence in law jointly with the noise alone need not give a limit measurable in it. Here each strong subsequential limit is measurable, so its joint law with the noise forces the same point-mass conditional law for the continuum construction. This yields strong convergence along the full sequence.

#### *Gaussianity test.*

A Gaussian marginal of variance $\sigma^2$ would bound the slopes of all affine supports of every convex conditional mean by $\sigma$, by positive exponential moments. I checked the inequality between Poincaré deficits by writing, for $m>1$, $$\operatorname{Var} h_m-\operatorname{Var} h_1
     =\mathbb E\operatorname{Var}(h_m\mid Z_1)
     \le\sum_{i=2}^m \mathbb E|\partial_i h_m|^2,\qquad
 \mathbb E|h_1'|^2\le\mathbb E|\partial_1h_m|^2.$$ Measurability in the full noise implies $\operatorname{Var} h_m\to\sigma^2$. The Gaussian interpolation identity in the proof gives equality only for an affine function, since two Gaussian vectors at correlation strictly between zero and one have an everywhere positive joint density. For its use here the mollified gradients converge almost everywhere. On a convex function the partial derivatives exist almost everywhere by monotone one-sided slopes along coordinate lines, and the derivatives of a convex mollification are squeezed by the left and right difference quotients. For a finite piecewise affine function it suffices to exclude the boundary hyperplanes. Uniform slope bounds permit passing to the limit in the interpolation identity. Thus the response to shifting just $Z_1$ would be linear in the shift.

The two lower bounds for this response have different consequences. At positive $\theta$ the forced continuation has positive gain per unit shift up to time $T/2$ and loses a bounded unshifted amount. At negative $\theta$ a strategy stopped by $\epsilon N^2$ can lose at most $\nu|\theta|\epsilon\|a_1\|_\infty\int\varphi$ from the shift, and a bounded unshifted amount depending on $\epsilon$. Dividing the latter inequality by a negative shift reverses the sign. One obtains a strictly positive lower bound on the slope and an arbitrarily small upper bound. The limits are taken first at fixed shifts using the $L^2$ change of density, then at large shifts and finally small $\epsilon$. This also rules out the degenerate Gaussian case.

#### *Time interpolation and topology.*

For signed tests use $\|g\|_2\le j\|\alpha\|_2$ and $\|\alpha\|_2\le N^{-2}\|\varphi\|_{L^2}$. This gives a uniform $L^2$ bound for pairings, hence convergence by approximation on $\mathbf 1_D e^{-ix\cdot\xi}$. For $r=s/2$ the high-frequency squared $H^{-s}$ tail outside radius $K$ is bounded by $(1+K^2)^{-s/2}$ times the squared $H^{-r}$ norm. The latter has bounded expectation by (2.7) and (4.10), so the Fourier argument works for all $s>0$. Restricting the zero-extended *field* to $D$ uses arbitrary $H^s(\mathbb R^4)$ extensions of the test with norms approaching the restriction norm. Thus it does not require boundedness of zero extension of test functions at a half-integer.

For the increments $w_i$ in Corollary 10, positivity and the one-Lipschitz update give $0\le w_{i+1}\le Pw_i$. The earlier averaging interval has order $N^2$ indices. Each kernel has size at most $C N^{-4}$ times a Gaussian spatial tail. Multiplying the averaged bound by $N^2$ leaves the normalized sum of $u_q-u_p$ stated in the proof. By stationarity it suffices to bound the second moment of that difference at the origin, where the same pinned field cancels. This gives a common second moment bound on the random Lipschitz constants away from time zero. It implies Cauchy convergence in mean square of the uniform norm by a finite time grid, whose mesh can go to zero after the fixed-time limit.

### I. Comparison with the other time regimes

#### *Spatial constant and time scaling.*

As a consistency check on the pinning in the answer, one can recover the symmetries of the full centered field. For $q>0$, $y\in\mathbb R^4$ and any finite list of positive times, the result implies $$\big(\mathcal U_{q^2T_i}(q\,\cdot+y)\big)_i
       \ \stackrel{\rm law}{=}\ \big(\mathcal U_{T_i}\big)_i .$$ Indeed the centered step fields at mesh $1/N$ have this identity with $y$ replaced by $\lfloor Ny\rfloor/N$ and mesh $1/(qN)$ on the right. The two integer horizons coincide exactly, and a common integer translation preserves the scenery law. On a smooth test $\varphi$, the corresponding test on the left is $q^{-4}\varphi((\cdot-\lfloor Ny\rfloor/N)/q)$. It tends in $L^2$ to the test with $y$, so the uniform signed-test bound in Corollary 10 and joint convergence give the identity. This works also for tests of integral one. No random constant from the choice of pinning is needed in this transformation.

#### *Checking the limiting membrane field.*

For $\int\varphi=0$ the low-frequency contribution of $8|\xi|^{-2}\widehat\varphi$ to its squared norm has radial integrand $O(r)$ at zero. This gives the required $L^2$ function $g_\varphi$. Write $Y=\mathcal X+F$. Both $\varphi$ and $\Delta\psi$ have zero mass, so the pinning terms in $F$ cancel from their covariance. The multiplier $64\nu_*^2|\xi|^{-4}$ in part H gives $$\operatorname{Cov}(Y(\varphi),\mathcal W(\psi))
   =-\frac{8\nu_*}{(2\pi)^4}
        \int |\xi|^{-2}\widehat\varphi(\xi)
                      \overline{\widehat\psi(\xi)}\,\mathrm d\xi.$$ One can take $\psi=g_\varphi$ by $L^2$ approximation. Since $\operatorname{Var} Y(\varphi)=\nu_*^2\|g_\varphi\|_2^2$, this gives $Y(\varphi)=-\nu_*\mathcal W(g_\varphi)$ in the specified coupling. It follows that the Gaussian part of (1.1) after projection is precisely BP's $\mathcal G_4^\omega$, including the sign. A check using only the variance would leave the sign undecided.

#### *Uniformity of the discrete bound.*

Take $L=\sqrt j\ge8N$. The difference between the two potential representations $Y_L$ and $Y_N$ is the single random increment at the origin for scales in $(N,L]$. Adding a spatial constant commutes with every stopping rule, so this change does not change the projection after embedding at $N$. Replacing the embedding itself by the one at $L$ would lose the estimate.

At either time $\lfloor j/2\rfloor$ or $j$, the probability of reaching stage $k$ in part C has an exponential upper bound. Its fourth moment cost is therefore bounded in total by $C\sum k^4e^{-ck}$. With $K=\lfloor\log(L/r_0)/4\rfloor$ stages, Cauchy--Schwarz on the default event costs $C(1+\log L)^4e^{-cK/2}$, bounded in $L$. Positive excursions are covered by (4.1) and the pinned part by (2.8). At a general start $x$ one subtracts $F_L(x)$ and uses stationarity of the increments of $F_L$. This proves the uniform fourth moment for the two endpoint values of $B_r$. The intermediate values are between them by monotonicity.

Write $A_k=(P^k+P^{k+1})/2$, $r=j-k-1$. Both waits leave at least $r$ steps. Thus $D_{j,k}=S_jY_L-A_k S_rY_L\ge0$. Its expectation is the mean odometer increment over $k+1$ steps. For $k+1\le j/2$ this is $O((k+1)/j)$ by concavity and (4.10) at $T=1/4,1/2$ and scale $L$. The $m_L$ terms cancel. The pinned difference at two sites has standard deviation at most $C|x-y|/L$, hence the fourth moment norm of the difference under $A_k$ is $O(\sqrt{k+1}/L)$. Interpolating now gives $$\|D_{j,k}(x)\|_2\le\|D_{j,k}(x)\|_1^{1/3}
                       \|D_{j,k}(x)\|_4^{2/3}\le C(k/j)^{1/3}.$$ Nonnegativity is essential for the estimate of the first norm.

For the gradient bound I checked the parity restriction explicitly. Lawler and Limic, Proposition 2.4.1 applies to the two-step law on its even lattice, in the basis given in Section 10. It can hold and move by either sign of each basis vector. Expanding one step from the other parity gives an $\ell^1$ bound $C/\sqrt{k}$ for the difference of $p_k(x,\cdot)$ and $p_{k+1}(y,\cdot)$ at neighboring starts. Interchanging the starts and averaging controls $A_k$. The two kernels at a single time would have disjoint supports. For $q=N^2/j\le1/64$ the choice $k=\lfloor jq^{3/5}\rfloor$ gives $k\asymp jq^{3/5}$ and $k+1\le j/2$. For starts of cells meeting $D$, $|x-y|=O_D(N)$, so $(k/j)^{1/3}$ and $N/\sqrt k$ are of order $q^{1/5}$, while $N/L=q^{1/2}$. The probability density $\omega$ gives (10.4) by averaging in $y$.

#### *Two orders of limits.*

At fixed $T>64$ the finite lists of projected stopping pairings converge by Section 8. The bound on the expected sum of their squares for orthonormal tests follows from (10.4) by the finite projection inequality and passes to the limit by capping. Increasing the finite list yields an $L^2$ series with the same bound. Its pairings agree almost surely on a countable set dense in $C_0(D)$, and both functions are integrable there since $\overline D$ is compact. This identifies the series as $W(T)^\omega$. Only the *difference* in (10.2) needs this regularity. Taking $T\to\infty$ gives convergence in mean square of that difference to zero.

Along $j/N^2\to\infty$ use (10.4) directly. The remaining term is the projected $-Y_N^{(N)}$ times $\nu/\nu_*$, converging in law by Section 2 and the fixed-support Fourier compactness argument. I checked that this argument gives a separate proof of BP Proposition 5.6 in the Gaussian case. Bounded stronger Sobolev norms give equicontinuous Fourier transforms on each frequency ball by testing against cutoff plane waves, and small tails in the desired norm by the bound in part H. This also covers bounded ranges of real $N$ using ordinary second moments on finitely many sites. Projection is continuous on $H^{-s}(D)$, since $\omega\in H_0^s(D)$ and the constant function belongs to $L^2(D)$. Thus the diagonal conclusion covers $j=\lfloor N^\alpha\rfloor$, $\alpha>2$, as in BP Proposition 5.7.

#### *A check independent of (10.4).*

Here is another way to recover the large-$T$ limiting law. By (4.10) and the finite projection argument just used, now on any bounded box with no projection by $\omega$, $W(1)$ belongs locally to $L^2(\mathbb P\times\,\mathrm dx)$. Put $\epsilon=T^{-1/2}$ and average over a spatial translation $z$ in $Q=[0,1]^4$ independently of the field. For every such $z$ the symmetry at the start of part I gives $\mathcal U_1(z+\epsilon\,\cdot)\stackrel{\rm law}{=}\mathcal U_T$. The covariance multiplier $|\xi|^{-4}$ up to a constant gives the same law for $[Y(z+\epsilon\,\cdot)]^\omega$ as for $Y^\omega$, since for zero-mass tests the phase cancels and the powers of $\epsilon$ cancel under the frequency change of variables. On the other hand, writing $w=W(1)$, Jensen gives $$\begin{aligned}
 &\int_Q\mathbb E\|[w(z+\epsilon\,\cdot)]^\omega\|_{L^2(D)}^2\,\mathrm dz\\
 &\qquad\le \int_D\!\int_D\omega(y)
   \int_Q\mathbb E|w(z+\epsilon x)-w(z+\epsilon y)|^2
                    \,\mathrm dz\,\,\mathrm dy\,\,\mathrm dx\longrightarrow0 .
\end{aligned}$$ Indeed cut off $w$ on a larger box and use continuity of spatial translations in mean-square $L^2$, uniformly for shifts of length at most $\epsilon\,\mathrm{diam}(D)$. The mean of $W(1)$ is constant and disappears. The averaged joint law thus couples the projected fields with an error going to zero. This gives the qualitative large-time law without a rate or a prescribed coupling. The uniform lattice argument is still needed for (10.2) in the specified coupling and for (10.3).

#### *Point variance and order bounds.*

Point evaluation does not follow from negative-order Sobolev convergence. For a real smooth compact test of unit mass at scale $\epsilon$ the inner covariance just below (10.6) is $1+O(r^2)$ for $r<1$ and $O(r^{-4})$ for $r>1$. This gives the leading logarithm. The bound from (4.10) uses only the common compact support and the $L^1$ norms, so it survives taking the limit at each fixed $\epsilon$. The pinned field has the same second moment bound on these tests. Thus the correction is uniformly bounded in $L^2$ even for a shrinking test. At an actual lattice site the same bounded error follows at scale $\sqrt j$ using $F_{\sqrt j}(0)=0$. In either case the covariance with the diverging Gaussian part has order at most the square root of the logarithm. This proves convergence of the variances as well as of the laws. The normalization is $$\frac{\nu^2\log(1/\epsilon)}{2\nu_*^2\log(1/\epsilon)}
       =\frac{\nu^2}{2\nu_*^2}=\frac{4\nu^2}{\pi^2},$$ agreeing with BP Proposition 5.5. The scaling identity above gives the same law after division by $\sqrt{\log T}$ at large $T$ for a fixed average of mass one, explaining why BP subtracts this average.

Equation (1.5) gives uniform logarithmic bounds since the Gaussian standard deviation ranges from $\nu_0$ to at most $\sqrt{2K_0}/\theta_0$ under BP Theorem 5.1. For the tail bound, there are at most $n+1$ terms with $a+b=n$ and $p_n(0,0)\le C(1+n)^{-2}$, giving $K^2=O(\nu^2\log j)$. The independent angular derivative has a Gaussian moment generating function with variance bounded conditionally by $K^2$ after taking the inner product with the gradient. Jensen introduces a factor $\pi/2$ in its argument, giving $\pi^2/8$ in the exponent of the proof. The resulting bound implies the two-regime inequality, summability at $\lfloor e^{k^2}\rfloor$ for each fixed relative deviation, and convergence of the ratio in mean square. The means at successive selected times are asymptotically equivalent by (1.5), so monotonicity fills the gaps.

### J. Source and computation checks

#### *References.*

Part 2A of that note gives the precise locators and checks the applicable hypotheses in BP, Lawler and Limic, Billingsley, Durrett and Axler. The walk estimates use the periodic local limit theorem and the maximum bound on the original walk. The gradient bound is taken on the aperiodic sublattice as above. The stopping times in the Brownian optional stopping argument are bounded. The martingale convergence uses second moment bounds. Billingsley's representation theorem is applied on separable spaces, with the levels and Gaussian coordinates included jointly. No assertion on convergence of the extremal process or on the law of an optimal stopping time is an input.

#### *Finite calculations.*

The following are numerical checks only. I ran a script, which is not posted.

-   The spectral multiplier after integration agreed at seven angles to relative error below $5\cdot10^{-16}$.

-   For a deterministic potential on a $5^4$ torus the recursions in (2.5) agreed through 63 steps to below $2\cdot10^{-15}$. The extension inequality was checked at five floors and 24 horizons. The torus test is only a check of deterministic identities.

-   Poissonized Green integrals gave $G(0,0)=1.239467121848$ to the displayed precision, with $G(0,0)-G(0,e_1)=1$ to numerical precision. Enumerating contact sets checked the total charge inequalities on 100 pairs of six-site demands. Integer path counts through step 160 also checked the dynamical comparison with the Green problem.

-   Sixteen integrals of the last-interval one-site expression agreed with the direct formula to relative error below $4.1\cdot10^{-14}$. The finite-clock conditional coefficient divided by the predicted limit was $0.9999999163$ at variance length $10^9$, using the density formula.

I also ran a second script, which is not posted. On all 63 nonempty subsets of the six sites, the total-charge coefficients were in $[0.441,0.807]$. For two neighboring sites, increasing the second demand from $1$ to $1.2$ at first demand $1$ decreased the first charge by about $0.0324$ while increasing the total by about $0.1352$. Exact path counts at six times $k=1,2,4,8,16,32$ gave $\ell^1$ distance $2$ at neighboring starts for $P^k$, and distances declining from $1.34375$ to about $0.28148$ for $A_k$. The waiting inequality and the corresponding spatial mean identity passed 318 finite torus tests. From exact return counts at unit scenery variance, $(\operatorname{Var} V_{2j}(0)-\operatorname{Var} V_j(0))/\log 2$ for the linear field of BP was about $0.40615$ at $j=256$, compared with $4/\pi^2\simeq0.40528$ in the limit.

### Conclusion

The proof gives a full-sequence limit with its spatial constant fixed by expectation. All cutoffs in its law are removed in a specified order, with integrability and uniqueness proved at the steps where they are needed. After the checks above I find no unresolved implication in the proof of the requested result or the additional consequences.

---

## Second part: report of a referee (GPT-6.3 Astra), which did not write the text

### Statement fidelity

Bou-Rabee and Panagiotis, source of their paper, lines 522–525.

~~~text
\begin{problem}[Diffusive limit in dimension four]\label{prob:d4-diffusive}
Let $d=4$ and $\sigma=1+2d\zeta$,
where $(\zeta(x))_{x\in\Z^4}$ are i.i.d.\ mean-zero Gaussian variables with positive variance. Show that, for every $T>0$ and every $s>0$, the fields $\bigl(u_{\lfloor TR^2\rfloor}-\E u_{\lfloor TR^2\rfloor}(0)\bigr)^{(R)}$ converge in law in $H^{-s}_{\rm loc}(\R^4)$ as $R\to\infty$, and identify the limiting field.
\end{problem}
~~~

Theorem 1, the text, lines 48–131, uses precisely this parallel, per-neighbor odometer, real N=R, lower-corner cells, fixed variance ν²>0, every fixed T,s>0 and the dual of the closure of smooth compact tests in the restriction H^s norm. Compare the BP source lines 705–722. The cutoffs and choice of a smooth scale decomposition are construction devices only. No conditioning, time averaging or projection out of constants in the answer.

The claimed limit is (ν/ν*) times W(T)−E W(T)−𝒳−F, with ν*=π/√8. Here 𝒳 and the barrier measures come from the **same** fine Gaussian scales, F from the independent pinned larger scales. W is the heat potential solution in (1.3), increasing the barrier first and then sending the negative initial value to minus infinity.

### Diffusive limit and identification — VERIFIED

I get the following checks of the proof in §§2–8.

1. **Representation and normalization.** BP Lemma 2.1 gives the update at every finite time. Indeed the maximum with the previous odometer is redundant by induction from zero. With ζ=(P−I)Y, subtract Y from the stopping recursion to get exactly this update. In the Fourier series the combination S₄+S₂/6 cancels the csc² term, leaving csc⁴/16. The multiplier after applying P−I on both sides is therefore constant ν*². The radial factor at zero is 4ν*²·2π²·16/(2π)⁴=1. The finite Fourier cutoff makes the periodization a polynomial in P, ensuring spatial independence of the fine increments beyond their range, even though covariances need not all be positive. The low-frequency expansion has cubic error in the angle. Rescaling it under the Schwartz integral gives the uniform O(t⁻²). Pinning makes the remaining variance integral at infinity convergent. The last variance scales have test variance bounded by the volume fraction of the dependence ball, integrable from k to infinity with bound Ce⁻⁴ᵏ. This also works for modulated indicators. Interpolating with the unit-interval L² bound gives summable H⁻ʳ norms for every r>0.
2. **Rare sites.** With m=2n−¾ log n, a=m/n, the factor N² exp(−a²n/2)n^(−3/2) tends to exp(−2c*). Reflection gives the killed density by subtracting the image at the negative initial point. Tilting at the common prefix k leaves one survival factor (1+k)^(−3/2), with two continuation factors (1+l)^(−3/2). The extra exponential of the path difference costs only a bounded shift since the integral of the squared distance divided by scale squared is bounded above the separation scale. The remaining sum over endpoint gaps is exponentially damped. Counting sites in shells costs exp(4l), the Green weight saves exp(−2l), and n^(l/n)≤1+l gives a summable power 3/2 at either end. This proves the two iterated negligible tails at lines 460–482, including the fixed-M order in the second. The continuum second moment with the energy weight has radial integral bounded near zero by ∫dr/[r log(1/r)^(3/2)]. The stopped tilted gap has mean b, so the positive martingale has no first-moment loss on bounded tests.
3. **Walk extrema.** In the cube estimate the crossing is first for the chosen site. A reference path therefore obeys both the barrier and endpoint conditions enlarged by its oscillation. The time mesh in exp(2(s−k′)) gives variance O(2^(−2i)) per grid edge. The second tilt costs exp(−c z²2^i) against O(2^(6i)) choices, retaining the killed path power even after the enlarged endpoint gap. The walk explores O(exp(2k)) cubes in expectation, independent of the field. The logarithmic barrier absorbs the remaining n^(3k/(2n)). The two-sided return estimate is summable away from the endpoints. For the lower estimate the number of visits has positive mean and bounded second moment by the weighted pair estimate. In stage k the collision union bound is O(exp(2k)k⁴ exp(−2(7−log 2)k)). Copying the fine fields only in the probability comparison avoids conditioning the walk increments on separation. Selecting the first fine success is independent of the coarser field. The actual stopping rule observes just present and past positions. Unconditional failure of the previous stage suffices, so no independence between stages is needed. This gives uniform second and fourth deficit moments including default.
4. **Singular source.** Local Newtonian energy controls the heat integral at μ-almost every point and local Lebesgue integrability controls the other representative. Delayed sources have densities bounded by one after absorbing the weight. On bounded boxes their weak limits can equally be obtained by weak L² compactness with diagonal extraction, extending to L¹ tests by truncation. Evaluation of the integral at any good point is such a test. For comparison, the two smoothings add 2ε to the age. For ages at most h their contribution to the trace error is bounded by the heat integral up to h+2ε. For older ages local gradient bounds suffice. Thus the sign of the source survives passage to the measure, and testing with the backward kernel removes the positive part. This addresses uniqueness on the singular support itself.
5. **Microscopic charge.** The Green multiplier is at least 1/2. Last exit gives G_Q e_Q=1, so comparison of potentials orders total charges, even though individual charges can decrease. That distinction is needed in both §§6–7. In (collapse) the tagged payoff must be positive for either charge to contribute. Under the tagged tilt the variance of an early difference is O_M(exp(−2L)), and its covariance with the whole tagged path up to each time is bounded by half that variance. The second edge tilt therefore preserves the n^(−3/2) endpoint factor. Barrier status changes at other sites cost O_M(εN⁻²) by the strip estimate. Substitution of r=b+d−u in the killed transition from gap α gives exp(2h_k−2k) exp(2d+2L−2u) times the initial normalization and αr. The positive payoff forces a Gaussian tail as r grows. This yields the tagged coefficient, then its residue-class average. Dyadic subdivision decreases the expected total per site. The Lipschitz estimate on the union of active supports is uniform in block size. Conditional variance after scaling is bounded by the unweighted nearby pair sum, at most C(exp(−k)+M/N)² by the weighted estimate. This proves joint convergence without supposing that fine sites within a block decorrelate.
6. **Identification of the source.** In §7 the normalized space-time source has factor N⁻⁴, from N⁻² for space and another N⁻² for time. It is dominated by the one-site measure times the time mesh. At macroscopic ages summation by parts against monotone ρ removes the alternating parity term at cost O(N⁻²) locally. At short ages, fixing h first makes the temporal replacement cost at most hH per lag summed in time. The boundary fraction is O((h+1)/M), followed by the two tails in step 2. On active sites complementarity holds for H−B−e, and the other sites have zero charge in both systems. Taking positive parts and using B≥0 yields exactly the total-charge error in (replacementbound). Rational bracketing is legitimate **after** summing over a block, with error at most mesh times active count. The count is controlled by ω_N. Sending M up and then δ down identifies the density exp(2d)J(b+d) against dt D_b. At the requested terminal time moving P onto the smooth test handles even age zero. No continuity of evaluation of a vague time measure is being assumed.
7. **Removing cutoffs.** A positive chance of a hit at b=1 forces J(1)>0. Restricting D₁ to bounded potential retains positive expected mass by finite energy. At an outside point the nearest-point comparison costs at most a factor four. Testing the potentials against this restriction gives a uniform first moment despite dependence, by the deterministic potential bound and the expected source per unit cube. If J diverged, the source on v≤M would diverge for each fixed M, forcing that first moment to exceed M times the retained mass for all M. Thus c₀=½ log J∞ is finite. Clipping F has uniformly negligible expected cost along the walk. The upper sandwich uses J∞ and the lower uses fixed D_b₀ before increasing b₀. This gives v∞,A−A=c₀+lim_b w_b,A+c₀. On default the longer rule costs Oδ(1/A) plus O_T(δ) by the deficit bound and concavity. Drop the default indicator only on the positive part. Uniform integrability follows from the two moment bounds on compact tests. The integral-one test identifies the deterministic shift c₀+E W(T), and arbitrary tests show that E W(T) is spatially constant almost everywhere. Only that deterministic mean is subtracted.

**Dependency checks.** Bou-Rabee–Panagiotis Lemmas 2.1, 2.3 and 2.4 require respectively the stated dynamics, independent atomless scenery for differentiation, and centered i.i.d. scenery for concavity. These hold. Proposition 5.6 requires centered i.i.d. positive finite variance in four dimensions, the identical scale and T,s>0. Alternatively the compact-support Fourier argument at lines 1903–1918 proves tightness directly from steps 1 and 3. On norm-bounded sets in H^(−s/2) the Fourier transforms are equicontinuous on compact frequency balls by testing against a fixed cutoff times the exponential and its frequency derivatives. The H^(−s) tails vanish uniformly. Extension of test functions then gives the asserted dual norm.

I used direct versions of the auxiliary estimates so no imported random walk or textbook estimate is needed. In Fourier inversion of λ^i only 0 and the all-π point have modulus one on the torus. Rescaling by √i there gives domination by a Gaussian, limits exp(−|ξ|²/8) with the second phase (−1)^(i+Σx), and uniform o(i⁻²) error by L¹ convergence. Exponential tilting of each bounded coordinate, stopped on first passage, gives the Gaussian maximal tail. Splitting at half time gives the off-diagonal bound. Brownian reflection and bounded stopping here follow by rounding a first hitting time up to a dyadic grid, using symmetry and independent increments after each grid stop, then continuity and the integrable finite-time maximum. Countable Gaussian constructions can be made by Gram factorization with independent normals and the stated grid continuity bound. For L² martingales use orthogonality of increments and the squared maximal bound from stopping at the first exceedance, then a summable subsequence of tail variances. For the subsequence coupling, the path and vague positive-measure spaces have countable determining coordinates and compact containment by the modulus and local mass bounds. Tightness extends to products by assigning summable error budgets. One direct construction takes nested countable Borel partitions of vanishing diameter in complete separable metrics, by successive small open balls and differences. Extract convergent cell probabilities diagonally. Finite covers on compact sets prevent mass escape at each level. Couple successive cell choices by the same uniforms via cumulative probabilities. For each fixed depth choices eventually agree almost surely. Representatives converge by completeness, giving the common realization used in §§6–7. Truncation and the displayed moment bounds justify passage of expectations.

### Mean and point asymptotics — VERIFIED

Lines 1524–1538 and 1931–2010. With T=1 expansion gives 2c*+¾ log 2+c₀+E W(1) after the two logarithms, before multiplication by ν/ν*. Concavity traps the scaled increment between the two log secants. At zero F_N vanishes, so the normal of variance n carries the point fluctuation up to bounded L² error. Its limiting variance after normalization is ν²/(2ν*²)=4ν²/π². Unit-mass mollification has the same constant since integrating κ in log scale contributes log(1/ε)+O(1). The concentration estimate follows from the squared norm of the unstopped mean visits, bounded by Cν²∑_{a,b<j}(1+a+b)⁻². The Gaussian rotation argument has length π/2 and hence exponential coefficient π²/8. Monotonicity interpolates the summable exp(k²) subsequence.

### Noise coupling, non-Gaussianity and time convergence — VERIFIED

§9. Discrete integration by parts gives the sign +Δ/(8ν*) on the shared Gaussian field. A stopped occupation g has (I−P)g=α−β by telescoping, with β a positive exit distribution. Hence edge energy ≤8‖g‖∞‖α‖₁=O(N⁻²). Cell gradients νN²g have uniform translation continuity and Gaussian spatial tails. Finite projection errors go to zero by the conditional variance inequality proved in the manuscript by Gaussian interpolation. Fixed-dimensional convex conditional expectations are precompact by the uniform Lipschitz bound and centering. The joint limit with every noise coordinate then fixes the function almost surely. If its marginal were Gaussian, every supporting slope would have norm at most its standard deviation by the exponential test. The conditional variance deficits force equality in one dimension and thus an affine conditional expectation. A positive shift earns a strictly positive slope by waiting T/2 then playing optimally, whereas a negative shift costs at most a slope proportional to arbitrarily small ε using the shorter rule. These bounds contradict affinity even for zero variance. For Corollary 10 use j²‖α‖₂²≤T²‖ψ‖₂² to extend to bounded-frequency Fourier tests. The positive time interval is essential in averaging the earlier w_r to bound N²w_i. The difference of the two stopping values cancels Y_N and has bounded second moment. Finite time grids then give the uniform L² assertion.

### Projected large-time limit — VERIFIED

§10, Proposition 11. On zero-integral tests the covariance multiplier is 64ν*²/|ξ|⁴, matching the integral of the BP §2.2 heat semigroup with multiplier 8/|ξ|² and the minus sign for Y. The wait deficit is nonnegative, has mean O(k/j) by concavity and bounded fourth moment by the stage argument. Interpolation yields (k/j)^(1/3). To verify the same-parity variation estimate directly, the two-step distribution puts fixed positive mass at zero and each needed distance-two displacement. Split off a fixed mixture component uniform on that pair. Conditional on its binomial number of uses, translation by the displacement costs at most twice the largest fair binomial atom, O((1+count)^(−1/2)) by the central binomial product. Averaging gives O(k^(−1/2)) by the variance bound for the count. Pairing adjacent ages handles the parity switch. With k of order j(N²/j)^(3/5), the two principal errors are both O((N²/j)^(1/5)). Projection kills the random change of pinning and the deterministic mean. Finite orthonormal sums and monotone convergence transfer this bound to the continuum L² norm. Moving horizons use tightness of Y_N and the lattice estimate directly. No rate for approximating the continuum Gaussian field by the lattice Gaussian field is needed.




### Step table

Files of mine, which are not posted, contain my calculations and the details behind each row; the last column names them. Line numbers refer to the source.

| Location | Step | Method | Evidence |
|---|---|---|---|
| BP source 817–831, the text, 48–59 | BP Lemma 2.1, update | cited result with hypotheses checked | scales |
| 182–227 | Lemma 2, positive finite range kernels | re-derived in full in writing | scales |
| 218–234 | Exact spectral integral | re-derived in full in writing | scales |
| 235–245 | Large-scale approximation and pinning bound | re-derived in full in writing | scales |
| 247–269 | Gaussian construction and normalization | re-derived in full in writing | scales |
| 270–278 | Optimal stopping identity | re-derived in full in writing | scales |
| 280–309 | Coarse joint convergence and interpolation | re-derived in full in writing | scales |
| 310–326 | Sobolev second moments | re-derived in full in writing | scales |
| 327–341 | Growth of the large-scale field | re-derived in full in writing | scales |
| 342–358 | Walk estimates including the parity term | re-derived in full in writing | scales |
| 359–389 | Barrier clock, reflection and tilting | re-derived in full in writing | scales |
| 390–414 | Lemma 3, one point and boundary strip | re-derived in full in writing | scales |
| 415–448 | Two points, including the shared prefix | re-derived in full in writing | scales |
| 449–482 | Green-weighted summation and the order of limits | re-derived in full in writing | scales |
| 483–516 | Continuum derivative martingale and energy | re-derived in full in writing | scales |
| 524–564 | Lemma 4, the moving boundary estimate | re-derived in full in writing | walk |
| 566–622 | Crossing inside a cube, metric and simultaneous prefix control | re-derived in full in writing | walk |
| 622–642 | Joint barrier and oscillation probability | re-derived in full in writing | walk |
| 642–656 | Walk maximum | re-derived in full in writing | walk |
| 657–678 | Returning to the straight barrier | re-derived in full in writing | walk |
| 680–702 | Lemma 5, a positive hit probability | re-derived in full in writing | walk |
| 703–732 | Independent trials with a separation error | re-derived in full in writing | walk |
| 733–749 | Adapted stopping and moment bounds | re-derived in full in writing | walk |
| 751–775 | Defining the representative | re-derived in full in writing | heat |
| 777–816 | Lemma 6, existence and stability | re-derived in full in writing | heat |
| 817–829 | Common domination and the sign at a charged point | re-derived in full in writing | heat |
| 830–855 | Two smoothings and the singular trace | re-derived in full in writing | heat |
| 856–880 | Comparison and measurable selection | re-derived in full in writing | heat |
| 180–181, 1081–1094, 1158–1169, 1504–1506 | Joint subsequences and expectation limits | re-derived in full in writing | heat |
| 884–900 | Complementarity and stability on a finite set | re-derived in full in writing | charge |
| 901–922 | Why the total has an ℓ¹ bound | re-derived in full in writing | charge |
| 934–994 | Proposition 7, collapsing neighboring prefixes without losing N² | re-derived in full in writing | charge |
| 994–1005 | Crossing discontinuities of the block demand | re-derived in full in writing | charge |
| 1006–1052 | Conditional mean and the coefficient, including the normalization | re-derived in full in writing | charge |
| 1053–1075 | Constructing J and checking its monotonicity | re-derived in full in writing | charge |
| 1076–1097 | Spatial averaging of conditional expectations | re-derived in full in writing | charge |
| 1098–1112 | Conditional variance and conclusion of Proposition 7 | re-derived in full in writing | charge |
| 1113–1140 | Proposition 8, time recursion and supports | re-derived in full in writing | evolution |
| 1141–1174 | Space-time normalization and tightness | re-derived in full in writing | evolution |
| 1175–1213 | Macroscopic ages and the period-two error | re-derived in full in writing | evolution |
| 1214–1249 | Local Green interaction and intermediate ages | re-derived in full in writing | evolution |
| 1250–1280 | Correcting the obstacle and the comparison domain | re-derived in full in writing | evolution |
| 1281–1307 | Random parameters and source identification | re-derived in full in writing | evolution |
| 1308–1326 | Observation at a specified time | re-derived in full in writing | evolution |
| 1329–1350 | Nonzero microscopic coefficient | re-derived in full in writing | cutoffs |
| 1351–1378 | Finiteness despite the growing first moment of the barrier measure | re-derived in full in writing | cutoffs |
| 1379–1399 | Random large-scale correction | re-derived in full in writing | cutoffs |
| 1400–1426 | Barrier removal | re-derived in full in writing | cutoffs |
| 1427–1443 | Sandwich for the lattice coefficient | re-derived in full in writing | cutoffs |
| BP source 899–912, the text, 1470–1478 | BP Lemma 2.4, concavity | cited result with hypotheses checked | cutoffs |
| 1444–1482 | Lowering the default without an unjustified exchange of limits | re-derived in full in writing | cutoffs |
| 1483–1514 | Decreasing limit and additive centering | re-derived in full in writing | cutoffs |
| BP source 3282 ff., the text, 1515–1518 | BP Proposition 5.6, tightness | cited result with hypotheses checked | cutoffs |
| 69–80, 1515–1522, 1903–1918 | Theorem 1, convergence in the required topology | re-derived in full in writing | cutoffs |
| 1524–1538 | Constant in the mean and the scaled increment | re-derived in full in writing | cutoffs |
| 1545–1575 | Proposition 9, identifying the driving white noise | re-derived in full in writing | noise |
| BP source 868–890, the text, 1576–1589 | BP Lemma 2.3, gradient | cited result with hypotheses checked | noise |
| 1580–1611 | Precompactness of the gradients | re-derived in full in writing | noise |
| 1612–1629, 1660–1680 | Conditional variance estimate | re-derived in full in writing | noise |
| 1630–1640 | Uniqueness on the common probability space | re-derived in full in writing | noise |
| 1641–1680 | What a Gaussian marginal would imply | re-derived in full in writing | noise |
| 1681–1712 | Two shifts contradict affinity | re-derived in full in writing | noise |
| 1714–1743 | Corollary 10, the spatial norm | re-derived in full in writing | noise |
| 1744–1763 | Interpolated convergence uniformly over positive times | re-derived in full in writing | noise |
| BP 954–1009 and 1039–1064, the text, 1764–1820 | Proposition 11, membrane representative | re-derived in full in writing | horizons |
| 1822–1852 | Changing the scale without changing the projection | re-derived in full in writing | horizons |
| 1853–1867 | Waiting cost in two norms | re-derived in full in writing | horizons |
| 1868–1880 | Direct variation estimate for the two ages | re-derived in full in writing | horizons |
| 1881–1891 | Balancing the errors | re-derived in full in writing | horizons |
| 1892–1903 | Passing the projected norm to the continuum | re-derived in full in writing | horizons |
| 1904–1929 | Moving horizons | re-derived in full in writing | horizons |
| 1931–1946 | One-point fluctuations | re-derived in full in writing | horizons |
| 1947–1979 | Continuum mollification and time scaling | re-derived in full in writing | horizons |
| 1980–2010 | Concentration and almost sure mean ratio | re-derived in full in writing | horizons |
