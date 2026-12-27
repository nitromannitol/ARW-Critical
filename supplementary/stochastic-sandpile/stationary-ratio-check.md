# stationary-ratio: check of the text

This report is by an AI model. No person has checked the proof.

[stationary-ratio.tex](stationary-ratio.tex): source that was reviewed `331a6b06842cf09e0a6b118008b534457602b54a1992b0cdded46d0935443a1c`, file here `91acd62f16344e9a7e0ab006a4f5e04f78414993e6ae07c2ad9ce3fc99923932`. Line numbers in the report refer to the source.

The file here differs from that source as described in its section "Provenance of this text". No theorem and no step of a proof is changed. The report asked for one repair, to state the interval on which the averaged functions in Lemma 6.1(3) are defined. The source named above contains that repair. The referee read the version before it.

Links in the report to files that are not in this repository are removed. Nothing else is changed in its wording.

---

## Report of the referee (GPT-6.3 Astra), 27 December 2026

## Independent referee report on A3, frozen v69

27 December 2026 · Full proof audit, 22 pages · LaTeX source

**Overall manuscript verdict — CORRECT AFTER REPAIR.** The only repair is to specify the domain of the graph-averaging assertion in Lemma 6.1(3). **Theorem 1.1 and the answer to A3 are CORRECT.** All uses of that assertion already have bounded heights on compact intervals. I find no remaining gap in either extremizer, existence of the limit, identification of its coefficient, the stopping rules or the finite search.

For $N=L\ge2$ the empty state uniquely minimizes the stationary mass and the full state uniquely maximizes it. At $N=1$ both masses are $1/2$, so both states attain both extrema. For the uniform drive on nonsinks with independent fair pair jumps,

$$
\lim_{N\to\infty}\frac{\log(\max_\eta\pi_N(\eta)/\min_\eta\pi_N(\eta))}{N\log N}
=\lim_{N\to\infty}\frac{-\log\pi_N(\mathbf0)}{N\log N}
=\lim_{N\to\infty}\frac{\mathbb E_{\pi_N}|\eta|}{N}=\rho .
$$

The paper proves $9/17\le\rho<1$. I obtain the explicit upper certificate $\rho<199/200$ from its two-site formula. The result specifies $\rho$ by converging finite bounds. It does not identify $\rho$ with the historical fit $0.94$.

### Source identity and verdicts

I read the frozen ratio source before consulting the companion and references. Both source hashes agree with the supplied manifest. All line numbers below refer to these bytes.

| Frozen file | SHA-256 |
|---|---|
| ratio.tex | `7e08ff500a0ee9e4ab6fa4b2c1a3b634e3b455b7e8728d190d0043ff529c8ec7` |
| extrema.tex | `2a4e33ba5fc54948964dbbc55382fcdb1a6a82bbc42cf376ef89543c3176109b` |

| Result and source lines | Verdict | Decisive check |
|---|---|---|
| `extrema.tex` Theorem 1, 16–70 | CORRECT | The second predecessor is distinct from the vacant predecessor even if the next outward site is a sink. |
| `ratio.tex` Theorem 1.1, 52–80 | CORRECT | Both entropy bounds match and both log corrections vanish. |
| Stabilization and weak order, 129–144 | CORRECT | Stopped drift, first excess and fresh unused arrows give commuting additions and fixed-site stationarity. |
| Signed equation, 146–182 | CORRECT | Maximum closure and the positive Green inverse give existence, bit divergences, monotonicity and restriction. |
| Lemma 2.1, 184–294 | CORRECT | The least inverse also checks arrows at zero-departure sites. Prefix deletion gives the stated geometric marginal. |
| Partition inequality, 296–305 | CORRECT | A local witness extends by zeros, giving the precise factor $\prod_j(n_j+1)/(N+1)$. |
| Proposition 3.1, 307–501 | CORRECT | The global conditional estimate precedes the unconditional product. The two-grid cover and amplification reach every length. |
| Flux and exits, 503–557, including Lemma 4.1 | CORRECT | Total divergence is increasing in the two exits. Conditioning on all first arrows left costs at most $k+1$ relative to acyclicity. |
| Outward construction and Lemma 4.2, 559–640 | CORRECT | The determining left starts the shifted list. Only the joint event of a valid fitting test and failure is bounded. |
| Lemma 4.3, 642–712 | CORRECT | The restricted squared density iterates to $\exp(o(k))$. The union covers all signed shifted inputs in the allowed range. |
| Section 5, 714–835 | CORRECT | The early bias costs $o(\log N)$ per row. The barrier handles large counts and a final incomplete block. |
| Schedule and rectangle estimate, 837–906 | CORRECT | Unrun slots give zero failures. Every scheduled slot pays the penalty. |
| Lemma 6.1, 908–1098 | CORRECT AFTER REPAIR | Specify compact $I$ in part 3. Parts 1, 2 and 4 and the bounded form of part 3 are correct. |
| Proposition 7.1, 1100–1365 | CORRECT | Positive discrepancy on separated compact pieces forces exact drops on success. The finite-net argument is uniform in its later tolerance. |
| Section 8, 1367–1501 | CORRECT | The two inverse signs, clipping, boundary terms and energy constant all check. |
| Corollary 9.1, 1503–1555 | CORRECT | Both Jensen directions, sharpness for rational tilts, termination and the two density bounds check. |

### Exact repair and its scope

At `ratio.tex` lines 945–946 replace the opening hypothesis of Lemma 6.1(3) with the following.

> Let $I\subset[0,1]$ be a compact interval. Suppose measurable $h_r:I\to[0,\infty)$ converge uniformly to a continuous $h:I\to[0,\infty)$.

Keep the displayed limit and the sentence about moving endpoints. Equivalently require uniformly bounded heights on arbitrary intervals and trim the ends. If compact path intervals were intended throughout, this simply makes that convention explicit.

The proof at lines 1090–1097 works on bounded height ranges. Uniform convergence to a continuous function on an **open** interval does not ensure such a bound. The issue can affect existence of the integrals. At each finite length, conditioning on the positive-probability no-witness event preserves the almost sure property that the first selected row reaches arbitrarily large discrepancies of either sign. For a countable sequence of such samples, put disjoint small intervals tending to zero inside their respective first cells, assigning infinitely many to each sample and sign. Use a constant height on each interval where the assigned signed discrepancy after rescaling has magnitude at least the reciprocal of the interval length. Join the plateaus linearly. This gives a continuous nonnegative $h$ on $(0,1)$ with $h_r=h$ uniformly, yet both parts of every left integral are infinite. This diagnoses the unrestricted reading of the selection argument. The proof of Proposition 7.1 establishes a common finite height bound **before** invoking averaging at lines 1162–1189. The repair changes no application or conclusion.

### Checks on the two new points

#### Full construction and finite observation

- With requirement $a$, supply $b$ and $p=a-b$, an even first prefix meeting $a$ overshoots by at most one. If it sends $w$ onward, the requirement $w+p$ gives divergence exactly the overshoot. An actual nonpositive requirement permits stopping and padding by zeros, even inside a fallback block.
- An invalid reference in the full construction triggers single-row fallback. A finite rectangle terminates without charging that block if the cuts are invalid, too shallow or too long, or the test windows do not fit. A valid failed test counts once even if its fallback later exceeds the available arrows. The penalty uses the original $J$, including the unrun suffix.
- Given lower prefixes and past blocks, every padded failure indicator $I_j$ satisfies $\mathbb E[\exp(I_j-\omega)\mid\mathrm{past}]\le1$. Integrate a fixed disjoint collection in decreasing order of top height. The conditional entropy comparison and the union over all data take place before choosing paths. On the compact positive graph pieces of lines 1193–1222 the fixed vertical margins exceed all $o(r^2)$ discrepancies and the $W,m_0$ allowances. Hence the rectangle does observe the actual attempted blocks there.

#### Finite characterization and certified termination

For $M_k(z)=\mathbb E_{\pi_k}z^{|\eta|}$ and either sign, partitioning $bk$ sites gives

$$
z^{\pm\mathbb E_{\pi_{bk}}|\eta|}\le M_{bk}(z^{\pm1})
\le\frac{((k+1)M_k(z^{\pm1}))^b}{bk+1}.
$$

Take $b\to\infty$ with $k,z$ fixed. The resulting bounds are

$$
L_k(z)=\frac{-\log((k+1)M_k(1/z))}{k\log z}
\le\rho\le
U_k(z)=\frac{\log((k+1)M_k(z))}{k\log z}.
$$

For each $\delta>0$ choose one rational $z>1$ with $t=\log z<c_\delta/2$. The two moment bounds are $e^{tk(\rho+\delta)}+O(e^{-(c_\delta-t)k})$ and $e^{-tk(\rho-\delta)}+O(e^{-c_\delta k})$. These errors are relatively exponentially small. Take $k\to\infty$ and then $\delta\downarrow0$ to obtain exactly $\sup L_k(z)=\inf U_k(z)=\rho$ over the stated pairs.

For precision $\epsilon>0$ rational, enumerate pairs fairly. At stage $s$ bracket the first $s$ pairs' two bounds to width $2^{-s}$ by rational bisection. For $q=a/b$, $b>0$, test $L_k(z)>q$ by $((k+1)M_k(1/z))^b z^{ka}<1$ and $U_k(z)<q$ by $((k+1)M_k(z))^b<z^{ka}$. All masses are rational by solving the absorbing chain up to mass $k+1$ and then the unique stationary system. Keep the largest certified lower endpoint and smallest certified upper endpoint. Stop at gap below $\epsilon$. The two variational equalities guarantee termination with no supplied concentration rate. The proof gives no small bound on the required chain sizes.

The direct two-site law is $(7,13,13,15)/48$. Thus $3M_2(128)=249095/16$ and $249095^{100}<16^{100}128^{199}$, proving the upper certificate. The distance-two restoration event has probability $1/8$ conditional on the required bits. Pointwise order supplies another factor $1/2$. The sum yields $2\rho-1\ge(1-\rho)/8$, exactly $\rho\ge9/17$.

### Independent check of the limiting coefficient

The full audit gives the proof in dependency order. Four points fix the existence and value of the limit.

1. The shifted-list map gives $\mathbb P(\mathcal T,D=z)=2^{-N}\mathbb P(\mathcal G_z)$ and $\mathbb P(\mathcal T)=(N+1)2^{-N}$. Thus $\mathbb P(\mathcal G_z)=(N+1)\pi_N(z)$. For density, the nested-average argument first gives potential concentration along a subsequence. One-sided tests at $N=k\lfloor k^{1/10}\rfloor$ amplify it to a probability at most $e^{-N/k}$. One can fix such an $N$ large enough to beat the block partition loss for all sufficiently long intervals. A larger prefactor handles the finite remainder.
2. The discrepancy is half the sum of signs. The tilt of mean $b/\sqrt{2t}$ costs $(b^2/4)\log(H/m)+o(\log N)=(b^2/2+o(1))\log N$ per site, with $H\asymp N^2$. The barrier works for $b^2/2>\rho$. Sending $b$ down to $\sqrt{2\rho}$ bounds the limsup of the normalized negative log no-witness probability by $\rho$.
3. Suppose a subsequence costs at most $\alpha N\log N$ with $\alpha<\rho$. Choose $\alpha/(1-2\theta)<\alpha'<c_0<c<g<\rho$. The conditional sign costs bound squared pair slopes. Doubling the spatial scale multiplies the height scale by four, yielding energy at most $(\alpha'/2)\log(1/a_*)$ on $[a_*,1]$. The small-height argument takes a fixed log-scale shift before sending the height to zero. The graph band precedes smoothing and net selection. The rectangle constant is independent of the later finite collection size. The clipped inverse equations and integration give $c_0(\int\chi)\log(1/a_*)\le2\int |B_h|^2+C$ with $c_0\int\chi>\alpha'$. Here smoothing is removed at each fixed $a_*$, and the separate $O(a_*)$ squared supremum bound keeps $C$ uniform. Arbitrarily small $a_*=4^{-K}$ give a contradiction, even with different fields for different $K$. As a check, $B=b\sqrt h$, $d=-b\sqrt h$ make the completed square zero and yield transport term $-b^2/2$.
4. The original log ratio equals $-\log\mathbb P(\mathcal G_{\mathbf0})+\log(N+1)+\log\pi_N(\mathbf1)$. The last term belongs to $[-N\log2,0]$. Both corrections vanish after division by $N\log N$.

### Checks and source record

| Independent test | Outcome |
|---|---|
| Direct chains · output | Exact rational absorption and stationarity for $1\le N\le5$, all fixed-site laws, sampler, strict edges, 682 partition checks and integer certificate passed. |
| Witness counts · output | All 14 targets on one to three sites agree with $(N+1)\pi_N$. At three sites, checking the first occurrence of each delivery parity sums all later possibilities exactly. |
| Signed inverses · output | 2,700 periodic two-site cases, 294 mixed-sign solutions. Every inverse recovered the counts. This tests the deterministic map only. |
| Stopped tests · output | Explicit joined witness, truncated fallback, invalid and shallow cuts, 512 prescribed window choices, 6,411 single-row cases and 256 schedules passed. |

The model and question match [A2–A3](https://github.com/nitromannitol/ARW-Critical/blob/main/conjectures/physics-conjectures.md). [Sadhu and Dhar](https://arxiv.org/pdf/0809.2615v1#page=10) provide the fit and a three-site vector. [Campailla et al., Lemma 4.6](https://arxiv.org/pdf/2612.07571v1#page=20) prove weak order with sink drive. [Campailla and Forien, Theorem 2.3](https://arxiv.org/pdf/2507.01572v2#page=5) give the sampler. I checked the relevant sections of [paired](https://github.com/nitromannitol/ARW-Critical/blob/main/results/03-hyperuniformity-in-one-dimension/paired.tex) and [stored-chips](https://github.com/nitromannitol/ARW-Critical/blob/main/supplementary/stochastic-sandpile/stored-chips.tex). The audit rederives the finite stack and density arguments and the needed forms of [Hoeffding’s inequality](https://userpages.cs.umbc.edu/lomonaco/f08/643/hwk643/Hoeffding.pdf) and the [Hardy–Littlewood maximal inequality](https://doi.org/10.1007/BF02547518). The public repository, its failure record and the targeted arXiv search yielded no other resolution of this particular limit in the material searched. The search establishes no claim of priority.

Local reference file hashes and web reader extract fingerprints distinguish byte hashes from text-extraction hashes. Verification manifest covers the frozen files and this audit. All computations were small, serial and low priority. The frozen sources remain unchanged.
