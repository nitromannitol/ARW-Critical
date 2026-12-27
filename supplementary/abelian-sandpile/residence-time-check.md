# residence-time: check of the text

This report is by an AI model. No person has checked the proof.

[residence-time.tex](residence-time.tex): source that was reviewed `a02730085e8777e61c2aa66b5ed67f525b3395dca6af288a054fc4ea3bc8c3bd`, file here `ec1ebcefd13c69ed4517c75a3d7363d64c9cfc7e6a8db100af9c8448c32fed4d`. Line numbers in the report refer to the source.

The file here differs from that source as described in its section "Provenance of this text". No theorem and no step of a proof is changed.

Links in the report to files that are not in this repository are removed. Nothing else is changed in its wording.

---

## Report of the referee (GPT-6.3 Astra), 27 December 2026

## Referee report on C12, residence time measured in additions

**Overall verdict — CORRECT.** Consider the stationary chain on $V=\{1,\ldots,L\}^d$ with loss in every outward direction. Let $\bar M$ be its mean stable mass. Count subsequent additions through the one that ejects the new grain, with $\mathcal T=0$ for loss in its own stabilization. For independent uniform addition sites in each of the four cases below, the frozen manuscript proves
$$
\mathbb E\mathcal T=\bar M\quad\text{at every }L,\qquad
\Pr(\mathcal T>t\bar M)\longrightarrow e^{-t}\quad(t\ge 0).
$$
This includes $\Pr(\mathcal T=0)\to0$. I find **no outstanding proof gap and no required repair** in this revision. The jump rate of a surviving label does not follow from mean activity. The manuscript bypasses that gap by counting all grains present initially. The crucial stochastic estimate sums over steps. I give a seven-site example below where the energy increases in conditional expectation at one step.

| C12 case | Threshold and destinations | Mean and strict limit, Theorem 1.1 | Immediate loss, Proposition 5.1 and interval calculation |
|---|---|---|---|
| Deterministic interval | 2, one each way | CORRECT | CORRECT, exact formula |
| Deterministic square | 4, one per direction | CORRECT | CORRECT, bounds |
| Stochastic interval | 2, independent directions | CORRECT | CORRECT, bounds |
| Stochastic square | 2, independent directions | CORRECT | CORRECT, bounds |

**Proposition 5.2 — CORRECT** for both specified end drives on the deterministic interval. In those two experiments $\mathcal T/\bar M\to0$ in probability and the immediate-loss probability tends to $1/2$. The proof also identifies each unscaled limit in total variation.

I read Ahmed Bou-Rabee’s C12 and the surrounding definitions in `arw-critical/conjectures/physics-conjectures.md` before the proof. The matching frozen `physics-conjectures.md` has the box and step conventions at lines 152–154, C12 at 248–254 and the stochastic rule at 321–323. Below **R** denotes line numbers in `snapshot/residence.tex`. The mathematical verdicts are based on the proofs. The finite computations are identified separately.

### What needs proof about the label

**Specification and example — CORRECT** (R37–54, 79–81). At each parallel step every unstable site fires **once** from its pre-step pile. Complete stabilization precedes the next addition. A fresh uniform injection of the $m$ outgoing slots into the $h_x$ grains gives both uniform selection without replacement and uniform assignment. Take all choices fresh across sites and steps. In the stochastic model the two directions are independent uniform draws, also independent of the injection. Multiple directions into the sink still count separately. Deliver only after all choices. This implements the given law even when the destinations coincide or $h_x>m$.

[Dhar–Pradhan v2](https://arxiv.org/pdf/cond-mat/0404019v2), pp. 1–2, specify the parallel convention on the line and the difference of the exit and entry addition indices. Their pp. 3–5, especially (7)–(10) and (13)–(16), explain the obstacle. Conservation gives expected toppling counts at fixed sites. A label present at $x$ moves in a step with probability $\mathbf1_{\{h_x\ge m\}}m/h_x$ given that pile. The heights and activity it encounters depend on its history and survival. Neither the walk in **moves** nor the stationary mean activity gives the proposed number of moves in a time window measured in **additions**. Equation (9) assumes precisely such a rate, and the passage to (10) also needs justification. The simulations, including cylinders, do not supply it. Even the convention $S(0)=1$ used around their (16) cannot be substituted for C12's strict $S(0)$ at finite $L$.

Start the $2\times2$ square at all threes. Add at $x$, call its neighbors $y,z$ and the opposite corner $w$. The parallel order $x,\{y,z\},w$ and the legal serial order $x,y,w,z$ both finish at $(2,1,1,1)$ in $x,y,z,w$ order. Their exit contributions are respectively
$$
 1/2+1/4+1/20=4/5,\qquad
 1/2+1/8+1/32+17/160=61/80.
$$
In the serial evolution the last pile has five grains and tag probability $1/4+1/64$. It would be incorrect to transfer a labeled law by commuting topplings. The exact replacement is to commute only **heights**, evolve conditional counts of pre-existing grains under the specified simultaneous update, and recover the new grain's law by stationarity.

### Whole-proof audit

#### 1. Stabilization, stationarity and counting — CORRECT (R56–75)

Set $N=L^d$ and $D=2d$. Let $P$ be the killed nearest-neighbor kernel with $K=I-P,\ G=K^{-1}$. Exit has finite mean by a fixed-direction run. Each firing reduces the conditional expected sum of $G\mathbf1$ over grains by $m$. Summing to a bounded horizon and using nonnegativity bounds the expected number of firings, including when several occur in one step.

With fixed outgoing packets, just before a first excess over stabilizing firing counts, a site has sent the same amount and received at most as much as in the stable result. It cannot fire. The comparison works with inputs delayed, and firing a preselected parallel set serially is legal on heights. Fresh unused stacks therefore give commuting height kernels $A_x$. Every state can reach the maximal stable state without firing, so there is one closed class. If $A$ is the average kernel, $(\pi A_x)A=(\pi A)A_x=\pi A_x$, hence $\pi A_x=\pi$. In particular, mass at height $j<m-1$ at $x$ contributes to height $j+1$ after $A_x$. Thus the one-site probabilities are nondecreasing and $(m-1)N/2\le\bar M\le(m-1)N$.

A surviving grain at a stable time has conditional probability at least $N^{-m}$ of moving within the next $m$ additions, by driving its site repeatedly until it first fires at exactly $m$. Iterating in blocks and using fresh uniform directions at moves proves eventual exit. Writing $O_k$ for the number of grains from time zero remaining after $k$ additions, this gives $\mathbb E O_k\to0$ at fixed $L$. A grain added at $i$ is present after step $k\ge i$ iff $\mathcal T_i>k-i$. Consequently
$$
 \bar M-\mathbb E O_k=\sum_{j=0}^{k-1}S(j),\qquad S(j)=\Pr(\mathcal T>j).
$$
No independence of lifetimes is required. Letting $k\to\infty$ proves the exact mean by the integer tail sum.

#### 2. Conditional counts and the two forms — CORRECT (R77–148)

**Conditional update** (R79, 83–87). Reveal the initial heights, additions so far and used destination slots. Immediately before a step, the fresh slots have yet to be revealed. Keep the assignment of names hidden throughout. Given an actual marked count $A_x^{\mathrm{mark}}$, the chance for any slot to carry a mark is $A_x^{\mathrm{mark}}/h_x$, even given its destination. Let $a_x$ be that count's conditional mean. Averaging over hidden names gives $p_x=a_x/h_x$ and remainder expectation $(h_x-m)p_x$. For active set $A$ and $n_{xy}$ revealed slots from $x$ to $y$ in this step, this gives
$$
 a'_y=a_y-m\mathbf1_{\{y\in A\}}p_y+\sum_{x\in A} n_{xy}p_x .
$$
At fixed past, the destinations and subsequent heights carry no information about the hidden assignments. This proves the recursion by induction. The slots' **mark indicators** need not be independent. At an empty site take $p_x=0$.

Splitting into units preserves $H=\sum h_xp_x^2$ before losses. A discarded unit costs its squared fraction. Replacing fractions by their average costs the sum of their squared deviations, at least half the squared difference of any two of them. A new unmarked grain adds a zero before averaging. Thus all averaging losses over all steps are paid for by the initial $H$.

**Lemma 2.1 — CORRECT** (R89–100). The energy $\langle u,Ku\rangle$ is $D^{-1}$ times the sum of squared differences over unordered edges, with exterior value zero. A path of length $r$ to the exterior yields $g_x=G_{xx}\le Dr$ by duality. The first-coordinate slab has mean exit time $d x_1(L+1-x_1)$, giving the row bound. For the less immediate $Pg\le g$, zero-extend into a larger torus with a collar. Subtracting a constant there preserves edge differences and energy. On the mean-zero space the sum of the squared dual norms of the edge differences is $D(J-1)$ for $J$ vertices. Indeed the edge outer products sum to $D K_{\mathrm{tor}}$, and one takes the trace against its walk Green operator on that space. Edge symmetry and $DJ/2$ edges give $2(1-1/J)$ each. Restricting the variational supremum back to the box therefore gives at most 2, also for an exit edge. Its average over neighbors is $g_x+(Pg)_x-2(PG)_{xx}=2+(Pg)_x-g_x$, proving the sign.

**Lemma 2.2 — CORRECT** (R102–121). With $b=a-ch,\ f=\mathbf1_{\mathrm{active}}(p-c)$, the conditional mean is $b-mKf$. The change of $\mathcal E(b)=b^\top Gb$ at this mean is
$$
 -2m\sum_{x\ {\mathrm{active}}}h_x f_x^2+m^2\langle f,Kf\rangle .
$$
Deterministic destinations add no variance. For independent routing the centered increments are $f_x(e_Y-Pe_x)$ with $e_Y=0$ on exit. Independence here concerns **arrows**. Since $PGP=G-I-P$ and $P_{xx}=0$, their energy contribution is $m\sum_x f_x^2(1+(Pg)_x-g_x)\le m\sum_x f_x^2$. With $h_x\ge m$ this gives exactly the stated upper bound
$$
 \mathbb E[\Delta\mathcal E\mid\text{past}]
 \le -m(m-1)\|f\|_{\ell^2}^2-m^2\langle f,Pf\rangle ,
$$
where this norm uses counting measure.

##### Why a stepwise bound fails, and the repair in Lemma 2.3

The last term can be positive. Here is an analytical check in the stochastic interval of length seven, starting full and adding at site 4. Mark all old grains. For three steps split every firing one each way. At step four send both units of each firing towards the center. Split at step five. This has positive probability in stationarity and gives successive height strings
$$
1112111\ \to\ 1120211\ \to\ 1202021\ \to\ 2020202\ \to\ 0204020\ \to\ 1022201 .
$$
Just before step five the active sites $2,4,6$ have fractions $15/16,13/16,15/16$. Just after it the active sites $3,4,5$ have fractions $7/8,13/16,7/8$. Fix $c=27/32$ in advance, as allowed in Lemma 2.3. On these three sites $f=(1,-1,1)/32$. On a line $g_i=2i(L+1-i)/(L+1)$, so $Kg=2\mathbf1/(L+1)$. All active heights now equal two. The **exact** conditional drift at step six is
$$
 -\left(2+\frac4{L+1}\right)\sum f_x^2-4\langle f,Pf\rangle
 =\frac{-5\cdot3/2+8}{1024}=\frac1{2048}>0 .
$$
Discarding the last term in Lemma 2.2 would therefore give a false bound. The revision retains it.

**Lemma 2.3 — CORRECT** (R123–148). For deterministic heights the first step has at most one active site, initially at height $m$ if present. Inductively the active sites have one parity and all heights are at most $2m-1$. That parity receives nothing, so firing leaves at most $m-1$. The opposite parity starts stable and receives at most $m$ per site. Hence $\langle f,Pf\rangle=0$. For stochastic heights use
$$
 -m^2\langle f,Pf\rangle
 \le \frac{m^2}{2D}\sum_{\{x,y\}\ \text{adjacent, active}}(p_x-p_y)^2 .
$$
Apply $-uv\le (u-v)^2/4$ on edges where both endpoints fire. Every other product vanishes. Let $B_s(z)$ be the loss of $H$ through averaging at $z$ in step $s$. For an active pair $x,y$, condition just before the step.

* If either site has height at least three it retains at least one unit. A specified slot from the other site arrives there with probability $1/D$, giving loss at least $(p_x-p_y)^2/2$ on that event.
* At heights two and two, send both from $x$ to $y$, one specified slot from $y$ to $x$ and its other slot elsewhere. Keep all other neighbors from sending to $x$. This prescribes at most $2D+2$ directions, each feasible even at the boundary. Then $x$ has just one unit of fraction $p_y$ and $y$ must fire again. Require its first next slot to go to $x$. The combined event has probability at least $D^{-2D-3}$. If $v$ is the updated fraction at $y$, extra arrivals are accounted for by
  $$
   B_s(y)+B_{s+1}(x)\ge 2(p_x-v)^2+\tfrac12(v-p_y)^2
   \ge \tfrac14(p_x-p_y)^2 .
  $$

Thus $c_d=D^{-2D-3}/4$ suffices in R140–142. No joint realization for different edges is needed. After taking expectations a local loss is counted at most $2D$ times, from at most $D$ pairs at each of two indices. Pad **within** each avalanche by idle steps, so there is no look ahead to another input. Consequently
$$
 \mathbb E\sum_{\mathrm{steps}}\left(\Delta\mathcal E + m(m-1)\sum_x f_x^2\right)
 \le (m^2/c_d)\,\mathbb E H_0
$$
even with $c$ reset from the exposed past before each relaxation. Only relaxation increments are included. Finite expected work and bounded mass at fixed $L$ justify summation. This is the precise repair of the drift problem.

#### 3. Stationary spatial input — CORRECT (Lemma 3.1, R150–172)

What is needed is $L^1$ flatness of the average height of any deterministic subcube of side at least $\gamma L$, around the **finite-box** $\bar M/N$. Whole-box concentration alone would leave the possibility of a macroscopic profile.

**Deterministic input — CORRECT.** I checked [Járai, arXiv v3](https://arxiv.org/pdf/1401.0354v3), Theorem 2.11, §2.3 and §4.1 (in particular Lemma 4.2 and Exercise 4.5). The finite recurrent class has uniform measure and each addition permutes it. On a line two holes forbid burning the interval between and including them. Conversely each component of a nonempty subset has a burnable endpoint if there is at most one hole, with singleton components automatically burnable. This gives the $L+1$ states and flatness with at most one missing grain.

On the square, Theorem 6.3(i) gives a single one-ended wired spanning tree in dimension two and Theorem 6.4 gives the same local limit along every wired exhaustion. Translations therefore preserve the limit $\nu$. [Járai–Redig v3](https://arxiv.org/pdf/math/0408060v3), Theorem 9.1 and §9.1, explicitly cover $d=2$ despite the dimension restriction in the paper's title. Their stable heights $1,\ldots,2d$ become $0,\ldots,2d-1$ by subtracting one. Only the static tail theorem is invoked.

Indeed, conditioning $h_0$ on the exterior of growing boxes gives convergence in $L^1$ to $\rho=\nu(h_0)$ by tail triviality. Its covariance with any exterior height is bounded in absolute value by three times the $L^1$ error. The fraction of pairs in a large tile at bounded separation vanishes, so the variance of the tile mean goes to zero. For a **fixed** tile, bulk convergence is uniform along translates receding from the boundary. A contrary sequence translated to the origin contains a nested exhausting subsequence. Tiling $Q$ loses at most $O_\gamma((s+\sqrt L)/L)$ of its sites for fixed side $s$. First take $L\to\infty$, then $s\to\infty$, also using $Q=V$. No uniform finite-volume covariance decay is assumed.

**Stochastic input — CORRECT by two routes.** I give the independent appendix check next, followed by the check of the shorter repository argument. Either one suffices.

##### Appendix A, independent finite-volume argument

**Sampler — CORRECT** (R286–296). [Campailla–Forien v2](https://arxiv.org/pdf/2507.01572v2), §§2.3–2.4, Theorem 2.3 and §4 give the fair initial half-toppling parities. The retained bit is (physical count plus half-toppling parity) modulo two. At initial count one it is the complement of that parity. It toggles on arrivals and stays fixed on departures. The proof in R296 works directly with all $D$ directions, including multiple exit directions.

After $z$ arrivals a site owes $1+z-b(z)$ departures in total. The increment per arrival is zero or two. The first-excess argument proves uniqueness and monotonicity of departure counts in inputs. In a restricted execution, moving actual external arrivals to the start can only increase requirements at intermediate moves. The final totals agree, proving the block restriction pathwise. Starting from stability the remaining departures can be made in pairs at threshold two. To see invariance, start from one grain everywhere and follow a single extra grain to exit before finishing. Every such departure is legal at physical count two. The walk uses arrows independently of the bits. Conditional on its path, bit flips preserve product fairness and unused arrow suffixes are fresh. Delaying the extra grain instead proves fixed-site invariance. Iteration gives $\pi_W$ for every deterministic extra input. This argument concerns heights alone.

**Lemma A.1 — CORRECT** (R298–315). For individual departure counts $J$, conservation at a partial execution gives $J=G_W(\mathbf1+t-h)+G_WZ$ with centered routing discrepancy $Z$. Since $t\le C_0L^2 K_W\mathbf1$, the nonrandom upper bound $G_W(\mathbf1+t)\le B L^2\mathbf1/2$ is available. Select the next source predictably. For coordinate $j$, the sum over sources of squared increment bounds is at most $8D G_W(j,j)$ by the edge identity, including killing. Up to the count cap the accumulated squared bounds are $O_B(L^3)$, and $O_B(L^2)$ for an individual edge count. After padding to $|W|\lceil BL^2\rceil$ steps the compensated exponential estimate gives a tail at most $2e^{-c_{\epsilon,B}L}$ per coordinate at level $\epsilon L^2$. A union bound suffices. For small $\epsilon$, reaching the cap contradicts $G_Wh\ge0$ on success. The estimates are uniform for fixed deterministic test inputs. Simultaneity below costs only a bounded number of such tests.

**Lemma A.2 — CORRECT** (R317–362). Run the sampler on $V$ with output $\eta$. Fix $k$ and an array of $k^d$ disjoint blocks of side $\ell=\lfloor L/k\rfloor$. Write $U=G_V(\mathbf1-\eta)$. A deterministic vector $s$ fits $A$ if it differs from $U$ by at most $a=\alpha\ell^2$ on $A$ and its in-box neighbor collar. Prescribe lower and upper inputs on each incoming edge $y\to x$ by rounding $s_y/D\pm 4a$ outwards and clipping below at zero. On a fitted block, global departure and edge-count errors at most $a$ imply $|N_{yx}-s_y/D|\le a+2a/D$. Thus the rounded and truncated prescriptions bracket all incoming counts, and $J^-\le J|_A\le J^+$ pathwise. No monotonicity of the final heights is claimed. An error at most $Ca$ per missing edge gives potential error at most $DCa$, since $G_A K_A\mathbf1=\mathbf1$. Let $t_A(s)$ sum the nominal edge inputs $s_y/D$ by receiving site and $w_A=G_A(\mathbf1+t_A(s))-s|_A$. Substitution into the two local noise equations and restriction of the global equation give
$$
 G_A\eta^-\ge w_A-Ca\mathbf1,\qquad
 G_A\eta^+\le w_A+Ca\mathbf1,\qquad
 \|G_A(\eta|_A)-w_A\|_\infty\le 2a .
$$
The directions of the first two inequalities are important. Fewer departures give the **lower** potential bound after accounting for the changed input. For the last bound the collar perturbation costs at most $a$ and the interior perturbation at most $a$. The cutoff $\psi$ given by distance to $A^c$ divided by $\sqrt\alpha\,\ell$ and truncated at one is concave along each coordinate line, so $K_A\psi\ge0$. The sum of $K_A\psi$ is at most $C\ell^{d-2}/\sqrt\alpha$. Hence testing the displays costs $O(a\ell^{-2}/\sqrt\alpha)=O(\sqrt\alpha)$ in block means. Removing the cutoff costs the same by bounded heights.

**Lemma A.3 — CORRECT** (R364–403). I checked the dependence of the scale and list on the law, as well as the pointwise approximation on collars.

1. Pick one maximizing site per enlarged block. Cubes of side $b=\max(1,\lfloor L/(k+R)\rfloor)$ containing these sites have bounded overlap since $b\le\ell$ and each site is within one step of its own block. Iterating the line evaluation inequality gives the terms $C b^{2|I|-d}\|\nabla_I v\|_{\ell^2}^2$. Including the endpoint differences only enlarges these sums. In the sine basis the tensor products of the squared difference operators have eigenvalues at most $(\pi R/(L+1))^{2|I|}$. Dividing by the number of blocks gives exactly the normalized sampling estimate R376–380.
2. For band $R$, the inverse multiplier is at most $CL^2/R^2$. After division by $\ell^2$ the weight is $O((k/R)^2(1+R/k)^{d/2})$. For $R\ge k$ this decays at least as $k/R$ in both dimensions. For $\theta k\le R<k$ sum $(k/R)^2$ dyadically. Both row and column sums are $O(\theta^{-2})$. Weighted Cauchy–Schwarz and Parseval give R389–392 with $C\theta^{-4}$.
3. Below $\theta k$ the covering radii $c\tau\ell^2R/(\theta k)$ sum after sampling to at most $\tau\ell^2$. The dimension per band is $O(R^d)$ and the radius ratio is at most $C\theta k^3/(\tau R^3)$. Substituting $R=\theta k\,2^{-i}$ gives log cardinality at most
   $$
    C(\theta k)^d\left[1+\log\left(1+C/(\tau\theta^2)\right)\right].
   $$
   It can be made at most $\zeta k^d$ by fixing $\theta$ small.
4. Average the squared high-frequency bound **in expectation** over more than $C\theta^{-4}/(\delta\tau^2)$ consecutive dyadic choices starting at or above $k_0$. For all large $L$ one deterministic $k=k(L)$ in this fixed finite range works. Markov's inequality then gives the stated probability. Pointwise clipping of the summed centers cannot worsen approximation to $U$. With $\tau=\alpha\sqrt\delta/8$, the failing fraction is at most $4\tau^2/\alpha^2=\delta/16$. This is within the stated $\delta/8$.

**Median argument — CORRECT** (R405–416). Let $r$ be a median of the spatial average on a standalone stationary cube of side $\ell$, and $r_A=\langle K_A\psi,w_A\rangle/|A|$. For a fixed list entry $s$, the blocks with $|r_A-r|>2\delta$ and the signs of their deviations are deterministic. Take $\alpha$ small enough that the preceding comparison errors are at most $\delta$. In a fitted block with good noise control, $r_A>r+2\delta$ forces the lower-input mean above $r$. Likewise $r_A<r-2\delta$ forces the upper-input mean below $r$. The two local runs on one block can be dependent. Different blocks use disjoint original bits and arrow lists, since collar inputs for the tests are prescribed from the fixed vector. The one test chosen per exceptional block has probability at most $1/2$ by a strict median inequality, **before** imposing noise or approximation conditions. If noise is controlled and at most $\delta k^d/8$ blocks fail to fit, at least $7/8$ of the tests must succeed if the exceptional set has size at least $\delta k^d$. The exponential moment at base two yields $c=(7/8)\log2-\log(3/2)>0$. The union over the list costs at most $e^{(\zeta-c\delta)k^d}$. Taking $\zeta=c\delta/2$ and then $k_0$ large makes this at most $\delta$. Bounded $k$ now makes the simultaneous noise error $o(1)$, however large its fixed bound.

Outside probability $2\delta+o(1)$, all but $2\delta k^d$ block means are within $3\delta$ of the same deterministic median. Partial blocks and uncovered strips cost $O_d(1/k+k/L)$ as a fraction of $V$. For $|Q|\ge\gamma^d N$, boundedness gives error $O_\gamma(\delta)+o(1)$ in expectation. Applying this also to $V$ eliminates the median. Sending $\delta$ to zero proves the required statement without assuming convergence of the medians or a limiting density.

##### Shorter stochastic argument and the two frozen background papers — CORRECT in the scope used

In `stored-chips.tex` (SC, lines 42–50) take storage bound $B=1$ and the deterministic two-cycle $0\leftrightarrow1$ as the storage kernel. It is irreducible and periodic, which is allowed. Releases at $1\to0$ are two independent jumps. Here I continue to write $K=I-P$ for the walk operator, called $\mathcal L$ in SC.

* **SC Lemma 2.1 — CORRECT** (104–134). The law used for the comparison is the field of **shifted bits at index zero**, with the product site data conditioned on $\mathcal G_V$. The acyclic arrow event $\mathcal F_V$ is used on the input side of the change of variables. The monotone signed equations have a least solution by minimum of supersolutions, bounded below by the strong law and $G_V\ge0$. Shifting at that solution converts any smaller supersolution into a witness against $\mathcal G_V$. The ordinary inverse has counts $q=-y$ and restores the acyclic layer. Partitioning by integer shifts preserves product measure, including fair phases of the two-cycle. Cycle inclusion-exclusion gives $\Pr(\mathcal G_V)=\Pr(\mathcal F_V)=\det K_V$. Nonnegative physical inputs above the one-grain baseline identify the terminal law by delayed additions. Extending a witness by zero proves heredity. On disconnected sets the witness condition factors by components.
* **SC Proposition 3.1 — CORRECT** (56–62, 139–239). The cited result is volume-exponential concentration for standalone cubes about one density in both dimensions. I checked the parts of its proof used here. The backward cycle deletions have geometric tails with mean $G_{ii}-1$ by the single-row determinant identity. Conditional on terminal bits, the positive shifted arrows in the ordinary inverse are fresh. For local and outer side lengths $l,N_{\mathrm{side}}$, with $H=O(l^2)$ and $v$ of order $\log N_{\mathrm{side}}$, the stopped inverse errors are $o(l^2)$ since $g_{N_{\mathrm{side}}}\log(2N_{\mathrm{side}})=o(l^2)$ at both allowed side ratios. The lower and upper signed sources then give disjoint-block tests. For the absolute-potential test the difference of the two ordered counts has mean $2a\mathbf1$ for the perturbations $\pm a K_A\mathbf1$, justifying the Markov bound in SC207.
* In SC211–224 the class cost per parent is $O(\log(CK_0/\epsilon))$ in the logarithm, against order $K_0^d$ subtests. The geometric sum over dyadic levels is bounded independently of their number. This yields subsequence concentration in the averaged potential norm. In SC226–238 the nonnegative cutoff detects mean deviations. The single-cube probabilities tend to zero, so multiplying them over a fixed positive fraction of the cubes absorbs the exponential cost of the net on the intermediate box of side $N_*(l)$. For the final separated boxes the deletion cost is dominated because $l^d\log(2N_*(l))/N_*(l)\to0$, with $N_*(l)=l\lfloor\sqrt l\rfloor$ in one dimension and $l^4$ in two. The resulting exponent is proportional to the final volume for fixed tolerance.
* `source.tex`, §4 (434–660), is cited at R288 for the method. Its Lemma 3.1 (318–333) and Theorem 4.5 (617–622) give the representation and concentration for the independent sandpile in $d\ge2$. Lemmas 3.3–3.4 (372–432) justify the cycle and inverse estimates just discussed. Lemmas 4.2–4.3 (517–568) use quadratic interpolation and the summable Fourier weights $M^2|\theta|^6$ below frequency $1/M$ and $M^{-4}$ above it. Their sum over dyadic $M$ is $O(|\theta|^4)$. In the interval version, bounded second differences already give the local $O(M^2)$ approximation by linear interpolation, and harmonic interpolation is linear. Thus the dimension restriction on this background paper is respected. The residence appendix uses its own sine estimate and requires neither signed stacks nor the stronger concentration rate.

Two minor clarifications for following the background estimates in `source.tex` are useful. In line 227 bound a transverse sine **difference** by $|\sin(a+h)-\sin a|\le |h|$. A relative bound with a factor $|\sin a|$ would fail at nodes. In line 565 the lower bound involving $|\gamma_U|$ is on the **absolute value** of the harmonic extension error, equal there to $|\gamma_U|(G_{U_0}\mathbf1)(x)$. Both estimates follow directly from the displayed functions. Neither requires a change to the residence proof.

**Transfer to a subcube — CORRECT** (R162). Let $U$ be $V$ with just the exterior neighbors of $Q$ in $V$ removed. For an event $E$ on $Q$, heredity and factorization imply
$$
 \pi_V(E)
 \le \frac{\Pr(b(0)|_Q\in E,\ \mathcal G_U)}{\det K_V}
 =\frac{\det K_U}{\det K_V}\,\pi_Q(E).
$$
Each deletion from the current set $W$ multiplies the determinant by $(G_W)_{xx}\le DL$ by cofactors and the path bound. The log cost is $O_d(L^{d-1}\log(2L))=o(|Q|)$, including for $Q$ touching the original boundary. It is absorbed by SC's volume exponent for each fixed tolerance. Boundedness and the case $Q=V$ give Lemma 3.1. No identification of the limiting density with a critical threshold enters C12.

#### 4. From the spatial estimate to strict survival — CORRECT (R174–209)

**Lemma 3.2 — CORRECT.** For $u=Gb$ with $|b_x|\le m$, the row bound gives $\|u\|_\infty=O(L^2)$ and $\langle u,Ku\rangle=\langle u,b\rangle=O(NL^2)$. In the fixed $r^d$ array of side $\ell=\lfloor L/r\rfloor$, bounding the tile means of $u$ by the supremum allows arbitrary dependence on $h$. Lemma 3.1 controls their pairing with $h-(\bar M/N)\mathbf1$. The residual costs at most $C\sqrt N\,\ell\sqrt{NL^2}$ by the line or row-and-column Poincaré inequality. The leftover fraction vanishes for fixed $r$. Dividing by $NL^2$ and then taking $r\to\infty$ gives the uniform $o(NL^2)$ estimate.

**Input and old mass — CORRECT.** With every grain present at time zero marked and every subsequent input unmarked, write $c_k=(\bar M/(1+\bar M))^k$ and $b_k=a_k-c_kh_k$ at stable times. Since $c_k-c_{k+1}=c_{k+1}/\bar M$, the pre-relaxation change to $b_k$ is $c_{k+1}(h_k/\bar M-e_X)$. The linear energy term **after conditional averaging over the new uniform site** is
$$
 \frac{2c_{k+1}}{\bar M}
 \langle Gb_k,h_k-(\bar M/N)\mathbf1\rangle .
$$
Since $h_k\sim\pi$ and $|b_k(x)|\le m-1$, Lemma 3.2 bounds the expected absolute value of this conditional mean by $o(L^2)$, uniformly in $k$. The quadratic term is $O(L)$ because the increment has $\ell^1$-norm at most three and $|G_{xy}|\le\sqrt{g_xg_y}$. Telescoping from $b_0=0$, with the changes in $c$ counted only at inputs, Lemma 2.3 gives
$$
 \sup_{k\le CN}\mathbb E\mathcal E(b_k)
 \le CN\,[o(L^2)+O(L)]+O(N)=o(NL^2).
$$
The averaging term is only $O(N)$ over the entire time interval because $H_0\le(m-1)N$.

For the boundary cutoff $\phi$ of R198, the discarded layer contributes $O(\epsilon N)$ and $\langle\phi,K\phi\rangle\le C N/(\epsilon L)^2$, including exit edges. Dual Cauchy–Schwarz makes $\mathbb E|\langle\phi,b_k\rangle|=o(N)$ for fixed $\epsilon$. Sending $\epsilon\downarrow0$ and taking expectations of the conditional counts gives $\mathbb E O_k=\bar M c_k+o(N)$ uniformly in this range.

**Tail recovery — CORRECT.** At $k=\lfloor u\bar M\rfloor=O(N)$ the factor $c_k$ tends to $e^{-u}$. The counting identity therefore gives $\bar M^{-1}\sum_{j=0}^{k-1}S(j)\to1-e^{-u}$, since $\bar M\asymp N$. To recover $S(\lfloor t\bar M\rfloor)$, average over the subsequent and preceding intervals with outer endpoints $\lfloor(t\pm v)\bar M\rfloor$, $0<v<t$. The two interval lengths divided by $\bar M$ tend to $v$. Monotonicity gives the right quotient as a lower bound in the limit and the left quotient as an upper bound. Send $v\downarrow0$. At zero the right quotient tends to one and the upper bound is one. Integer-valuedness gives exactly the desired strict event. This avoids subtracting estimates with uncontrolled errors at consecutive times.

#### 5. Initial loss and end drive

**Proposition 5.1 — CORRECT** (R211–245). The top stable height has probability at least $1/m$ at every site. On input there the label must move, and exactly $1/L$ of all site-direction choices leave $V$. This gives $1/(mL)$.

For the upper bound, condition on input $x$, mark just that grain after input, and set $c=0$. Then $H_0\le1$, $\mathcal E(a_0)=g_x$, and Lemma 2.3 gives $\mathbb E_x\sum_s\sum_{y\in A_s}p_{s,y}^2\le C(g_x+1)$, summing over all steps and their active sites. Fixed-site invariance and conservation give
$$
 m\,\mathbb E_x\sum_s\mathbf1_{A_s}=G e_x .
$$
For depth $r$, each factor in the product cutoff of R235 has second differences between $-2/r^2$ and zero, including the join to the plateau. Hence $\psi_x=1$ and $0\le u=K\psi\le C/r^2$. The final $\psi$-weighted tag mass has expectation at most the survival probability. Summing its expected decrements and using the last two bounds gives
$$
 \Pr_x(\mathcal T=0)
 \le m\,\mathbb E_x\sum_s\sum_{y\in A_s}p_{s,y}u_y
 \le C\sqrt{(g_x+1)(Gu^2)_x}
 \le C\sqrt{g_x+1}/r ,
$$
since $Gu^2\le\|u\|_\infty\psi$. On a line $g_x\le Dr$. On a square the sine expansion bounds $g_x$ by $C\sum_{i,j\le L}(i^2+j^2)^{-1}\le C\log(2L)$. Summing at most $2d L^{d-1}$ sites per depth gives the respective upper bounds $CL^{-1/2}$ and $CL^{-1}\log^{3/2}(2L)$. These bounds do not assert a sharp equivalent in every model.

**Exact deterministic interval atom — CORRECT** (R247–260). A full occupied segment of length $n$ with input $j$ has final hole $n+1-j$ by the weighted sum modulo $n+1$ and recurrence. The tent $u_z=\min(z,j,n+1-z,n+1-j)$ in R251 has the required Dirichlet second difference, with a double source when the two indices coincide. Each end sends out once, so an adjacent hole receives one and never fires. For input $i$, exactly $L+1-i$ of the $L+1$ recurrent states allow an exit on the left. In these states the first topplings advance one site per step, and site 1 fires only at step $i$, so such an exit requires the shortest path, from piles of height exactly two. Its probability is $2^{-i}$ in each eligible state. Reflection adds disjoint right exits. Thus
$$
 \Pr(\mathcal T=0)=\frac{2\sum_{i=1}^L(L+1-i)2^{-i}}{L(L+1)}
 =\frac{2(L-1+2^{-L})}{L(L+1)} .
$$
This gives $1/2$ at $L=1$ and leading term $2/L$.

**End-drive assertions — CORRECT** (R262–283). Repeated right additions move the rightmost hole rightward until filled, eventually reaching the full state. On the recurrent cycle the hole index moves by $+1$ or $-1$ modulo $L+1$ for a right or left input respectively. Both the right-only drive and the independent fair choice of ends have the unique uniform stationary law, even when periodic, with $\bar M=L^2/(L+1)$. A right input gives first-step right loss with probability $1/2$ in $L$ states, and all-left loss with probability $2^{-L}$ only in the full state. Reflection gives the same atom $(L/2+2^{-L})/(L+1)$ for the fair drive.

Reflect if necessary so the initial input is at the right. Preassign independent fair directions at moves, count right as $+1$, and let $2Z+1$ be the first hitting time of $+1$ from zero. Reflection counting gives
$$
 \Pr(Z=n)=2^{-(2n+1)}\binom{2n}{n}/(n+1).
$$
This agrees with the one-end short-time calculation in [Pradhan–Nagar v1, §III](https://arxiv.org/pdf/cond-mat/0403769v1). There are $Z+1$ right steps up to the hit. In the coupling below, each ends the tag's movement in one right-input wave. The first wave has already begun, leaving $Z$ **subsequent** right inputs. Their waiting time $T_*$ is $Z$ under one-end drive and $\sum_{i=1}^Z W_i$ under fair drive, where the $W_i$ are independent of each other and of $Z$, with $\Pr(W_i=j)=2^{-j}$ for $j\ge1$.

Both $T_*$ and $Z$ are finite almost surely and independent of the initial uniform hole. With probability tending to one that hole exists farther than $T_*+2Z+3$ from both ends. It shifts by at most one site per input, hence stays farther than $2Z+1$ from either end during these inputs. Left waves miss the tag. Each right wave moves it left until a right step exits or reaches an already fired site. Thus $\mathcal T=T_*$ on the good event. Its complement bounds total variation distance, proving both unscaled limits and hence collapse on the mean scale. At fixed $L$, runs of $L+1$ right inputs occur infinitely often. Each contains a wave starting from the full state, forcing any survivor to move. This gives eventual exit and the same counting proof of the mean. There is no uniform integrability of these mean-normalized end-drive times.

### Independent finite checks

These are **computations**, separate from the limiting proof. I used small, low-priority rational or integer calculations only.

* `tiny.py` enumerates pre-step routings and tracks an actual single tag. It solves the finite absorbing equations, allowing repeated stochastic states, with symmetry reduction. For a selected stochastic tag its independent direction can be generated first. I checked stationarity, the balance of labeled occupancy, and the counting identity through four additions on intervals of lengths 1–3 and both side-two squares. Some exact results for uniform input are below.

| Box | Rule | $\bar M$ | $\Pr(\mathcal T=0)$ |
|---|---|---:|---:|
| $L=2$ interval | deterministic | $4/3$ | $5/12$ |
| $L=2$ interval | independent | $7/6$ | $185/432$ |
| $2\times2$ square | deterministic | $55/8$ | $3447/20480$ |
| $2\times2$ square | independent | $8419/3782$ | $19742275546557/50432223130640$ |

* `ends.py` reproduces the two scheduling probabilities, verifies the interval odometer and both input atoms for every recurrent state and input through $L=9$, and counts first-passage strings through $n=6$.
* `adjacent.py` averages the 64 ordered routings in the positive-drift example. It also checks that the problem occurs with the actual coefficient $c_1$. Append one untouched occupied site on the right to the length-seven trace. On length eight the half-toppling sampler can first discharge each initially owed single jump, leaving ordinary pair stabilization. The script propagates integer weights through at most 100 single-site pair topplings per branch. Each unresolved state's final mass is bounded between zero and its current mass. This certifies $5.96<\bar M<5.97$. The conditional drift is a concave quadratic in $c$. At $c=M/(1+M)$ for the two bounding values $M=5.96,5.97$, it equals $431/2906496$ and $6197/62183552$, both positive.

### Record of the reviewed files

SHA-256 values below identify the review. The four snapshot entries passed `sha256sum -c SHA256SUMS`. The repository copies of the question and both background TeX files matched the snapshot byte digests. I checked the corresponding public PDFs for numbering.

```text
f2113e3f9a6d660e12e6c31ea6cb720b163cca4657ce03117785b4aa6331ae81  BRIEF.md
9c545b414e71c4b5536cef40a6b9b49bec9bcbd4afb76a17feb85aa7ed9b2058  snapshot/SHA256SUMS
ecf8232f014eab947d5df84dcc5037ca424b4cb9d9d2638764226cdd57a7802d  snapshot/physics-conjectures.md
a02730085e8777e61c2aa66b5ed67f525b3395dca6af288a054fc4ea3bc8c3bd  snapshot/residence.tex
c1b8f093cdbf185204649ff461129dbdb22598afdb1ff0c144fd332d0d5d1dc4  snapshot/source.tex
cc23be6927767deab72470f487b5d5f4ea2db31e18d673b5156bcd19c73f31bc  snapshot/stored-chips.tex
ac9dc3cf8d59c4a95525a59402f03f5978be5f757a1f844625f03e2ebc707b62  results/06-point-source-shape/source.pdf
c3b8fa047cef32f308f39e25293f64489b67acabdc61db67a19276dba8e7966a  supplementary/stochastic-sandpile/stored-chips.pdf
```

The last two paths are relative to the supplied public ARW-Critical repository. This review concerns the cited stationary inputs and arguments relevant to C12. It makes no assessment of unrelated point-source or fixation claims. The four-case proof closes using only the exact label dynamics, stationary spatial flatness and the counting identity.
