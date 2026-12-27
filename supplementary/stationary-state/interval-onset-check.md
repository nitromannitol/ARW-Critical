# interval-onset: check of the text

This report is by an AI model. No person has checked the proof.

[interval-onset.tex](interval-onset.tex): source that was reviewed `e254f8a7a73c5cb5dfa469a8567095b01b50420b685ba45800ff3b1230874e00`, file here `10e9921fb152748d3f0d4378896eaf97cb1265ed4cf61e5e25376f5f39dbe667`. Line numbers in the report refer to the source.

The file here differs from that source as described in its section "Provenance of this text". No theorem and no step of a proof is changed.

Links in the report to files that are not in this repository are removed. Nothing else is changed in its wording.

---

## Report of the referee (GPT-6.3 Astra), 26 December 2026

## Independent referee report on the revised interval submission

**Entire onset question — CORRECT.** The revised submission identifies a unique computable first rate $\lambda_*$ for the symmetric interval problem. **The limiting density is one at the onset itself.** I found no gap requiring repair. The answer is exact by two-sided rational approximation. No closed form is claimed.

**Separate numerical bracket — CORRECT.** The integer certificates give $19/100<\lambda_*<29/100$. I independently reproduced all 20,000 output rows from the submitted input. The estimate $0.2101$ relies on an unproved extrapolation.

The [recorded question, item 2](https://github.com/nitromannitol/ARW-Critical/blob/main/CONJECTURES.md#2-extremal-inputs-on-an-interval-answered-no) and [archive A1](https://github.com/nitromannitol/ARW-Critical/blob/main/conjectures/archive.md#ahmeds-early-notes-and-limit-shape-program) concern comparison of two extrema to stationary density. The [interval paper](https://github.com/nitromannitol/ARW-Critical/blob/main/supplementary/stationary-state/extremal-interval.tex) answers that comparison in the negative. My verdict concerns the remaining [onset problem, item 2](https://github.com/nitromannitol/ARW-Critical/blob/main/PROBLEMS.md#2-extremal-inputs-on-an-interval-where-the-avoiding-density-first-equals-one) specified by `BRIEF.md`. I checked the public records. The personal note itself was not supplied.

### Exact answer

Let $Y_n$ be the largest mass of an active input that avoids both endpoints, chosen after seeing the common stacks. Initial occupation counts as a visit. Write $y(\lambda)$ for the almost sure limit of $Y_n/n$. The jump rate is one and the sleep rate $\lambda$ is positive and finite. Put $s=\lambda/(1+\lambda)$.

Draw independent paths from the origin with independent fair steps north or east. Mark every vertex independently with probability $s$, including the origins. Start with $T_0=\{(0,0)\}$. From each $(x,c)$ take every $(y,k)$ with integer $k\ge c$ and $(x+k,y)$ marked on the next path. Their union without multiplicity is the next set. Put $D_m=\min_{(x,c)\in T_m}c$. For $I=\mathbb Q\cap(1/8,1/3)$, positive integer $m$ and rational $0<z<1$, the exact determination is

$$
\begin{aligned}
\lambda_*&=\sup\left\{\frac{s}{1-s}:s\in I,\ \mathbb E_s\sum_{(x,c)\in T_m}z^{c-m}<1
          \text{ for some }m,z\right\}\\
&=\inf\left\{\frac{s}{1-s}:s\in I,\ \mathbb E_s D_m<m\text{ for some }m\right\},\\
y(\lambda)&=1\quad\Longleftrightarrow\quad \lambda\ge\lambda_* .
\end{aligned}
$$

**Sections 1–6 suffice.** Write $v(s)=\inf_m\mathbb E_s D_m/m$. There is a unique $s_*$ with $v(s_*)=1$, and $\lambda_*=s_* /(1-s_*)$. The two tests certify the strict sides of this root. The lower-deviation estimate has two jobs. It rules out almost-full avoidance when $v>1$, even after choosing the missing sleepers. It also drives the low-cost part of the endpoint sum to zero for $z$ close to one. The other test follows from the infimum. Strict decrease near the crossing rules out an interval invisible to both tests.

For fixed $m$ and integer cap $k$, the finite scanner calculates $\Pr_s(D_m>k)$ and the expected number of distinct endpoints of cost $k$ by rational linear equations. The two omitted tails have explicit upper bounds tending to zero. Starting with $[1/7,1/2]$ in the rate coordinate, enumerate both strict tests at both trisection points. At least one point differs from the root and eventually gives a certificate. Each round retains at most two thirds of the previous interval. The procedure needs neither convergence constants nor a large numerical witness. Its termination gives no useful running-time bound.

See the typeset proof review, its LaTeX source, and the whole-proof check. Locations below refer to the revised onset.tex, before the attachments.

### Verdicts on the proof

| Claim | Verdict | Reason checked |
|---|---|---|
| Theorem 1.1, lines 59–75, 239–243 | CORRECT | The strict tests meet at the unique crossing. The weak inequality on the full-density side is justified below. |
| Theorem 1.2, lines 86–94 | CORRECT | Subadditivity, both quantitative estimates, continuity and strictness follow in that order. Strict decrease is asserted only for $0<s<1/2$. |
| Level law, greedy costs and translation, 98–111 | CORRECT | Each offset uses earlier words. Cutting at a level boundary leaves fresh marked levels, also for prescribed cost increments. |
| Stabilization, order independence, limit and monotonicity, 113–128 | CORRECT | A first excess jump is impossible. Countably many deterministic inputs suffice. Disjoint blocks of a fixed size are iid for the ergodic theorem. |
| Sweeps and reversal with holes, 130–154 | CORRECT | The reverse origin precedes the choice of witness. The hole at site $i$ costs one at $i+1$. |
| Proposition 2.1, necessity, 156–165 | CORRECT | The final cost is $m-1+\eta_m-z_m\le m$. Restoring marks at a fixed set of $h$ omitted words costs a factor $s^{-h}$, affordable by (1.5). |
| Proposition 2.1, sufficiency including equality, 167–171 | CORRECT | Fixed blocks, a reserve of order $m$ and the sitewise minimum of the two quotas suffice. The promise is total mass and avoidance. |
| Moment bounds (2.5)–(2.6), 174–184 | CORRECT | Conditional mean and variance use one extra level in the maximal second coordinate. |
| Lemma 2.2, 186–206 | CORRECT | The mean test follows from the infimum. The endpoint sum is submultiplicative. Cauchy–Schwarz and (1.5) control its low-cost part in the converse. |
| Finite rational tests, tails and search, 208–243 | CORRECT | Padding, last emission, finite expected absorption time and both neglected tails check out. Separate calculations confirm eight two-word pairs and six three-word pairs. |
| Upper estimates (3.1)–(3.2), 251–261 | CORRECT | Exponential moments of normalized block costs are uniform. The last excess block costs at most one extra block in the mean comparison. |
| Lemma 3.1, 263–278 | CORRECT | The stopped exponential bound includes the crossing step. Its exponent absorbs the rounded schedules and all starts. |
| Domination, fourth moment and coverage, 280–315 | CORRECT | Shared-word centering gives martingale differences. Overlap probabilities are summable in the separation parameter. |
| Lemma 3.2, 317–355 | CORRECT | Disjoint windows give expected coverage of order $tN$. The target chosen in the translated future is independent of the shift and the preceding words. |
| Lemma 4.1, 365–428 | CORRECT | The three contributions to the weighted tile sum are uniformly controlled. Conditional expectation suffices even for overlapping child tiles. |
| (1.5), (1.6) and continuity, 430–442 | CORRECT | Each new tolerance has boundedly many drops. The logarithm of the required length is $O((1+r)^3)$ at tolerance $2^{-r}$. |
| Compulsory unit and differentiation, 444–475 | CORRECT | Word-specific partial derivatives agree for all compulsory times. The integrable prefix bound dominates differentiation. |
| Regularity and witness changes, 477–509 | CORRECT | $(2s)^L$ controls zero runs. The time changes preserve the total and first moment. Balanced pairs move both coordinates and the selected mark together. |
| Inverse multiplicity, 511–546 | CORRECT | The low-cost prefix can be spliced into the high-cost continuation if the gap exceeds $L^9$. Fixed remaining costs determine the cells up to the stated margins. |
| Density, pivotal swaps and strict decrease, 548–568 | CORRECT | Completed moves have bounded total density distortion. A direction swap charges a pivotal mark after the swap. The finite-length gap beats the approximation error. |
| Elementary lower bound, 570–591 | CORRECT | The largest witness forces absent suffix marks, giving $\lambda_*\ge3-2\sqrt2$. |
| Elementary upper bound, 593–601 | CORRECT | Revising at most the preceding choice uses an unread suffix and gives $\lambda_*\le(\sqrt{65}-5)/8$. |

#### Equality checked independently

Write $m=n-2$ for the interior length. Fix $0<\alpha<1/2$, $p=2s/(1+s)$, $\gamma=p\alpha$. When $v\le1$, fix $k$ with $\mathbb E D_k\le k(1+\gamma/8)$ **before** taking $m\to\infty$. With no loss on the first $\lfloor\alpha m\rfloor$ sites, each fresh requested level earns one unit of reserve if it has a mark. Thus the binomial reserve $W_0$ is at least $\gamma m/2$ except with exponentially small probability. The reversed words on successive blocks give independent costs $D^{(j)}$ with law $D_k$ up to the first failure. Complete the trials independently thereafter and consider

$$
W_j=W_0-\sum_{a=1}^j(D^{(a)}-k).
$$

The policy pays for block $j$ out of the existing reserve exactly when $D^{(j)}\le W_{j-1}$, equivalently $W_j\ge k$. For $j\le m/k$ the mean loss is at most $\gamma m/8$. The greedy exponential moment and an exponential Markov bound over all prefixes give centered losses at most $\gamma m/8$ except with exponentially small probability. Thus every proposed reserve is at least $\gamma m/4\ge k$ for large $m$. Every selected level is then physical.

Each sweep loses at most $\lfloor\alpha m\rfloor+k-1$ advertised sleepers on success. Keep the smaller jump quota $u_i$ and its own bit $\eta_i$ at each site. Write $L_i,R_i$ for the counts of left and right jumps through that quota, with $R_0=L_{m+1}=0$. Both incoming counts can only decrease relative to the supplying sweep. Hence

$$
z_i=u_i+\eta_i-R_{i-1}-L_{i+1}\ge0.
$$

The two outward counts $L_1,R_m$ vanish. The quota bound ensures avoidance, and summation gives input mass $\sum_i\eta_i$. A union bound covers both sweeps on the same stacks. Let $m\to\infty$, then $\alpha\downarrow0$. No favorable drift, independence of the sweeps, or identification of individual final sleepers is needed.

### Verdicts on the sharper bracket

The strict estimates in (1.4) have separate finite proofs. All rates below are sleep rates unless the mark probability $s$ is indicated explicitly.

| Claim | Verdict | Reason checked |
|---|---|---|
| §7.1, simultaneous increases and (7.1), 607–627 | CORRECT | Sum over deterministic index vectors before using suffix independence. Each accepted enlargement contradicts maximality, including at the last site. |
| Prefix responses, rejection and two rises, 629–636 | CORRECT | Each retained value has a feasible prefix at its specified supply. Flattening can lose a possible rejection, which only increases the upper bound on survival. |
| Upward matrix and contraction, 638–651 | CORRECT | The last ceiling is $999130789$ billionths. My exact matrix gives all six ceilings, and $0.999131^{1000}<3213/5000$ pays for slope $1.001$. |
| $\lambda_*>19/100$ | CORRECT | The exponential estimate yields $v(19/119)\ge 1.001$. |
| §7.2, list promises, extension and resetting, 653–667 | CORRECT | The levels are chosen before the new word. Its last promised state supplies the extension. Paying the old last price permits an arbitrary new list. |
| Deletion, tie resolution and projection, 669–679 | CORRECT | The surviving old levels end before the first new level. Ties prefer the right. The final price rises by one per pruning step until membership. |
| Truncated scan and true minimum, 681–689 | CORRECT | The eighth bit has probability $29/79$. The distance stays conservative and no possible minimum at most eight is missed. Larger minima use the increasing list and are fully charged. |
| Restoration inequality (7.3), 691–698 | CORRECT | A coupling restores the input law before each fresh word. Excess pays the terminal price of the **old** list. The initial cost of 13 disappears on division by length. |
| Directed rounding and thinning, 700–706 | CORRECT | Aggregate equal states before branching. Off the increasing list, downward propagation gives lower bounds attainable by thinning. The mean charge is separately rounded upward. |
| Original table and finite propagation, 708–715 | CORRECT | My calculation from the raw table recovered every one of the 20,000 output rows byte for byte. |
| $\lambda_*<29/100$ | CORRECT | Including the restoration charge gives $v(29/129)\le 70332771956986/70368744177664<1$. |

#### Independent integer checks

For the lower sign, lower.cpp reconstructs the truncated joint count law and propagates integer masses with denominator $100^{21}73^{11}238^{22}$. The $3,147$-row matrix has $8,326,039$ nonzero entries. The maxima for powers one through six, in billionths, are $1080284345$, $1028568879$, $1010564457$, $1003234171$, $1000279147$, $999130789$. Each is attained at the zero response. See the run.

For the upper sign I wrote upper.cpp from the mathematical specification. Its sole data input is the original price table. It reads no supplied transition code, reports or output vector. I included **all 20,000 distinct lists**, including 891 zero-mass lists, in the membership test. The $19,109$ positive rows give $48,789$ distinct nonempty suffixes. The increasing list is row $17,461$ from one. A separate test checked all $25,066,353$ admissible combinations of row, minimum, distance and offer by explicit levels and tie-breaking. Among $2,762,015$ distinct row, relative-price and deletion combinations, 434 project to zero-mass rows.

My full traversal made 9,435,847,773 state visits. It accounted separately for 17,260,027,709 units lost to branch flooring and 116,100,801,932 units left empty. Together they give the fallback of 133,360,829,641. I checked the integer mass at both handoffs. An independent empty-state recursion agreed at each one and at the root. An uninterrupted run with bounds and arithmetic checks reproduced every progress count, final counter and byte. Comparing the fresh vector with the input gives 4,173 gains, 14,936 decreases and 891 unchanged rows. See the propagation log and mass checks.

prices.py independently uses the first success in price-sorted order to get the exact charge. The following quantities are in grid units, $D=2^{46}$.

| Quantity | Integer |
|---|---:|
| Grid size $D$ | 70,368,744,177,664 |
| Ceiling after exact averaging | 69,168,424,051,144 |
| Charge with per-step upward rounding | 69,168,424,051,169 |
| Excess mass before weighting | 117,881,803,460 |
| Weighted restoration cost | 1,164,347,905,817 |
| Rounded charge plus restoration | 70,332,771,956,986 |
| Margin below $D$ | **35,972,220,678** |

### Reproducibility and scope of the other claims

| Claim | Verdict | Evidence and limits |
|---|---|---|
| Current revision, embedded evidence and recovery commands | CORRECT | All 81 listed files and the supplied manifest were hashed. I recovered both attachments independently from the TeX and the PDF. Two passes of pdfTeX reproduced the extracted text and both attachments. |
| Archive contents and light checks | CORRECT | The 76 support members and the 64 reproduction members match the corresponding files byte for byte. Both `verify.py` runs and `offers.cpp` matched. This alone cannot establish either transition bound. |
| Supplied strict verification commands | CORRECT | All 15 byte comparisons in the full replay passed, including both lower and both upper verifiers. |
| Optional full output command | CORRECT | The supplied `--write` command also reproduced every output byte. I verified its success exit on two failing controls, where both ordinary checks rejected. |
| Rational examples, alternate truncation and two-point search | CORRECT | Both test decisions ran. The separate height cutoff in the submitted check also works. The supplied search starts with the §7 bracket. `bracket.py 1/8` stops at that starting bracket. It does not exercise a refinement. |
| Legal orders, quotas and largest-witness diagnostics | CORRECT | The replayed cases cover 119,380 inputs in both orders, 61,782 paths and 54,204 shifts. The independent exhaustive test includes 661,568 inputs. |
| Reversal with holes and joined-sweep diagnostics | CORRECT | The sweep test matched 1,244 avoiding runs and 1,200 joins with 968 successful nonempty test blocks. I also checked 89,432 deterministic joins. |
| First pivotal swap and capped-response diagnostics | CORRECT | The local tests reproduced 251 mark flips and 42 direction flips, and 1,947 of 1,955 possible enlargements detected after compression. This is consistent with the deterministic tests. |
| Finite scanner diagnostics | CORRECT | The scanner log matched 6,300 samples and 61 exact pairs. I independently derived the two- and three-word examples above. |
| Physical offer diagnostics | CORRECT | The replayed physical checks include 126,124 offers, 336 late marks in 2,237 eighth-vertex cases, and 20,000 resets. My exhaustive local comparison used the original catalogue. |
| Reversed-quota and sampler diagnostics | CORRECT | The quota test matched 2,880 cases with 24,098 paths. The sampler check matched 400,000 geometric and 200,000 split draws and 1,200 short quota samples. |
| Sanitizer diagnostic in the submitted check | CORRECT | Both upper programs give 601,320,897,179,992 on the control based on the seven most frequent **initial design** lists and the increasing list. See explicit row numbers. The sanitized primary lower run matched its reference text. |
| Optional witness reconstruction | CORRECT | The fixed-seed design and two deterministic updates recovered all 771,115 input bytes. Only the final table gives the strict inequality. The proof may start directly with it. |
| Reversed-quota finite law and sparse dominance | CORRECT | The least feasible reversed index vector gives the cutoff distribution. The rightmost eligible state minimizes cost at the requested vertex. Both sweep orders and the sparse minima passed 1,065,216 deterministic checks. |
| Unused two-word helper | CORRECT | Its bound on the optimized cost is valid in exact arithmetic. The extra argument explains why a bare comparison to two greedy costs would miss a term. It is absent from both strict tests. |
| Saved means, empirical standard errors, paired fit and interpolation | CORRECT | I recomputed all eight rows and the uncapped result from the saved records. The paired fit gives $r=0.616314184\ldots$ and the interpolation $0.21011142\ldots$. |
| Optional simulation build commands and record mapping | CORRECT | I compiled both sparse programs, checked the paired batch runner and compared the documented parameters with the available fields in the records. |
| Bias model, accuracy of $0.2101$ as an onset, sign at $0.210$ | UNDECIDED | The model is expressly heuristic. No rigorous error or sign follows from the empirical standard errors. |
| Historical simulation reruns | UNDECIDED | I checked the saved records and diagnostics. I did not regenerate the long empirical trials or verify historical claims about prior runs. |
| Agreement of supplied historical manifests | CORRECT | All four old document entries agree across the two inventories. For 65 of 72 listed members corresponding bytes are here and match. The four revised documents have different digests. |
| Original complete ZIP, missing old documents and earlier review | UNDECIDED | The original ZIP, seven old files, and the cited earlier report and check are absent. Their historical byte identity cannot be certified from manifests alone. |
| Replacement input and overlap with it | UNDECIDED | The other table identified by `d131ffbb…` is absent. Its printed totals add correctly. Its transition, list overlap and other empirical comparisons are unnecessary here. |

Five aggregate batches supply counts and two moments for 2,248 trials, 17 paired batches give 480 trajectories, and 256 uncapped observations are separate. I used the paired 512-word means for the fit. Taking $r=0.5$ or $0.7$ gives $0.21134271$ or $0.20862599$ respectively. See the independent record audit. The estimates are numerical observations only.

### Checked SHA-256 hashes

CHECKED.sha256 gives one checked digest for each of the 82 delivered files, with paths relative to the project directory. The principal ones are below.

| File under `source/` | SHA-256 |
|---|---|
| `SHA256SUMS` | `a9b2b8ab2f93db3beda564dcd4ad9f071ba08456b22173067196d3b75904b44b` |
| `ANSWER.md` | `2fe0273f302b5e1daca05b291085d8bf8051afed42fbc0e4d8b94a2cb5ca3dcc` |
| `ANSWER.pdf` | `ede908f0d424cce97cbc921bd5eea326fb0e0514871c04a156cdf5a0762b5a2d` |
| `CHECK.md` | `47f543395767b7dcdf5e49122c4b06d88fa1bfabf7c40dde0eecdbf8135a4c81` |
| `onset.tex` | `e254f8a7a73c5cb5dfa469a8567095b01b50420b685ba45800ff3b1230874e00` |
| `onset.pdf` | `684dea1e404ccd3e5571ddf32a77c4978be7383533bb1a0a015c2d044e5b708f` |
| `prices.txt` | `d2963188b9df107723b6da779ebc2b6dc75818aa47bc19e0735a61777746d546` |
| `price-output.txt` | `ff8854f8cdfa0ffeaa8f02f5fcf015a6bec80ba408b4039c1b3ba46947564220` |
| `support.zip` | `19d3185c6370008604fbb1d6c84deb38327917b7e5a5cc0b59f7efc23fa72797` |
| `reproduction.zip` | `cef52c3ba590ef49cd4a0aac7ee929d204ba36707994f856a63f4357eb7f331d` |
| `calculation/finite_tests.py` | `555cad74401cfc14ac73e3ebe7471b7b3bb3ee00e393f4e546a946a98b45db2b` |
| `calculation/bracket.py` | `4ce9f66a8b82b151cae5ca1e8591f64c25e02e6432bb723edae990e36e9b423d` |
| `calculation/certify_lower.cpp` | `313df52a045b5d054bba006328cbd185e8e5527ea0ff435ea0424cb16c03d181` |
| `calculation/low19_exact.cpp` | `6a785227076338def9580c858d148044995ca85aa3c624c5ad697e3a293e211d` |
| `calculation/price_upper.cpp` | `1ec2858ddbca645c77e0d8bb101d14a72977cee0dd58cf2ae6d57121e6060464` |
| `calculation/check_prices.cpp` | `2d0f0d4946d21cd0435629f39016af37204a0c35c62092922fa08c8aa01655fa` |
| `calculation/replay.sh` | `3fd6a61da92edb2024bbc5ea9802f00b62c90cbed7ccc8d986beee4a65681362` |

See reproduction commands for the two independent calculations, evidence recovery and replay. The unknowns about earlier materials and the bias model do not enter the verdict on the revised theorem or its certificates.
