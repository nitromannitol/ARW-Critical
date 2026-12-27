# alternating-spinners: check of the text

This report is by an AI model. No person has checked the proof.

[alternating-spinners.tex](alternating-spinners.tex): source that was reviewed `d7a2e8e5ad013865755237cb7f105bf5df61b7588d1879163295eb3a0e4ee5cc`, file here `c646f58ae0b6de7cf9647a81f100394731207a0281310dc939eb02f84af97868`. Line numbers in the report refer to the source.

The file here differs from that source as described in its section "Provenance of this text". No theorem and no step of a proof is changed.

Links in the report to files that are not in this repository are removed. Nothing else is changed in its wording.

---

## Report of the referee (GPT-6.3 Astra), 27 December 2026

## Referee report on *Point sources in alternating spinner sandpiles*

**Overall verdict — CORRECT.** I found no blocking gap in the frozen mathematical argument. The paper gives an implicit almost sure limit for each of the four menus under each fixed i.i.d. phase law, including either constant start. It also proves a genuine shape-only disproof for HV and AB under all those laws. The stronger quantifier over **arbitrary prescribed fields** applies to the obstruction to the joint formula and to the specified weak mass limit in HV and AB. A separate construction disproves universal convergence of mass for prescribed fields in all four menus.

**Audited source** snapshot/alternating-spinners.tex, 2,372 lines, SHA-256
`d7a2e8e5ad013865755237cb7f105bf5df61b7588d1879163295eb3a0e4ee5cc`.

Full proof audit · Source and dependency checks · Every Lean declaration · Independent finite checks

### Answer to the original question

H and V send to the two horizontal and two vertical neighbors respectively. A sends to the four cardinal neighbors, B to the four diagonals, and C to all eight. Each firing pays one chip per destination and changes the letter only at that site.

The [public Markov paper, Table 1 and Theorems 1.1–1.3](https://github.com/nitromannitol/ARW-Critical/blob/main/supplementary/stochastic-sandpile/markov-spinners.tex) treats a two-letter flip as irreducible but excludes it from the ordinary point theorem by the connectivity test that joins possible successors of a common predecessor. The stationary-density result includes it. The default flip field has independent fair first letters on one realization for all sizes. The additional convention permits prescribed first letters. HVA has three letters. No positive transition hypothesis has been inserted in the new results.

**Joint prediction versus shape alone.** For HV and AB, write $w=1,3$ respectively, equal to the maximum stable height. A firing in column $X$ forces more than $(X-j)(X-j+1)$ individual firings somewhere in each column $0<j\le X$. The proposed firing profile near the circular edge has coefficient $\rho/w$ times squared inward distance. The inclusions and profile would force $\rho/w\ge1$. The wired mean is strictly below $w$, with a direct proof even for subsequential stationary means. The contradiction works for every legal prefix meeting the relevant bounds, every choice of phases, fields varying with $n$, and subsequences. For stabilized piles, weak convergence to the proposed uniform disk at any $0<\rho<w$ would force the profile and inclusions by §4, so even that mass limit alone is impossible.

This calculation leaves shape alone open for an arbitrary field. The i.i.d. shape proofs add a supporting-line estimate, a sector comparison, and a local contact argument. Constant phases use exact integer tables. Nondegenerate i.i.d. phases use rarity estimates, different in AB and HV. These show **straight boundary segments**, independently ruling out every disk radius in the stated cases. No inference from nonconstant density to noncircularity is needed.

#### What replaces the prediction

Write $s=\sqrt n$. In menu order HV, AB, AC, HA the cycle matrices $W$ are $I,3I,4I,\operatorname{diag}(2,1)$ and the maximum stable heights $B_*$ are $1,3,7,3$. Define $\mathcal L u=\operatorname{tr}(W D^2u)$. For a fixed i.i.d. law or independent site probabilities periodic with a fixed period, let $v_{l,A}$ be the least signed solution of the zero-input problem on the integer ball of radius $l$ with cycle collar $\lfloor i^TAi/2\rfloor$. Set $F(A)=\lim_l l^{-2}\mathbb E v_{l,A}(0)$. With $D=\sqrt{\det W}$, $q(x)=|W^{-1/2}x|$ and $\Phi=(2\pi D)^{-1}\log(1/q)$, there is a unique nonnegative compactly supported $U$ with $U(0)=+\infty$, a continuous extension of $U-\Phi$ with $\mathcal L(U-\Phi)\in L^\infty$ distributionally, and $F(D^2U)=0$ a.e. on $O=\{U>0\}$. The answer is
\[
 K=\overline O,\qquad f=\mathcal L U+\delta_0,\qquad
 \tfrac14\mathbf1_O\le f\le B_*\mathbf1_O\quad\text{a.e.}
\]
Almost surely $k_n(\lfloor s\,\cdot\rfloor)/(2n)\to U$ in $L^1$ and locally uniformly off the source. The individual firing count divided by $n$ therefore has limit $2U$. The measures $n^{-1}\sum_i z_n(i)\delta_{i/s}$ converge weakly to $f\,dx$. The inner and outer dilations of $K$ control fired and visited sites, $K^\circ=O$, the radial function is positive and Lipschitz, and the mean per fired site tends to $1/\operatorname{area}(K)$. This determines the limit without presupposing its homogeneity or using the point experiment to define $F$.

#### Strongest proved distinctions

In this table $p$ is the probability of the first letter in the menu name. “Biased near an endpoint” means sufficiently close to either 0 or 1, with no explicit numerical threshold. The limit characterization above applies throughout the table.

| Menu | Either constant start, $p=0,1$ | Nondegenerate i.i.d., $0<p<1$, including fair |
|---|---|---|
| **HV** | Nonconstant density. Sides with diagonal normals. | Nonconstant density for every $p$. Sides with axial normals. Mass differs from the constant start. |
| **AB** | Nonconstant density. Sides with axial and diagonal normals. | Nonconstant density for every $p$. Sides with axial normals. Mass differs from the constant start. |
| **AC** | Nonconstant density and $f\le13/2$ a.e. The period-three stripe has different limiting mass. No shape-only disproof here. | Nonconstant for laws biased near an endpoint. The fair law has a unique limit. Homogeneity and disk shape for fair AC remain undecided by this paper. |
| **HA** | Nonconstant density. Horizontal sides with vertical normals and an open interior patch of height 3. | Near either endpoint the density is nonconstant and the proposed $\sqrt2$-aspect ellipse is excluded. For fair phases $f\le47/16$ a.e., so the mass differs from the constant limit. Fair homogeneity and the proposed shape remain undecided by this paper. |

Within each menu both constant starts have the **same limiting operator, potential, mass and shape**. This equality need not hold for the finite firing histories. The fair HA estimate bounds the density on the whole plane. It separates two laws because the constant HA density saturates on an open patch. It does not prove that fair HA is nonconstant. For AC the distinguishing field starts with C on columns divisible by three and A elsewhere. The paper does not claim a mass distinction between fair AC and constant AC.

The periodic-law result includes deterministic periodic fields and is invariant under translating the probability array. It does not give the i.i.d. shape conclusions for every periodic pattern. One fixed binary field built on nested square annuli realizes uncountably many subsequential **mass** limits in each menu. The proof uses a continuous path of laws whose midpoint differs from at least one endpoint in each menu. This gives no such assertion about the number of different shapes. General ergodic fields and equality of the average fired density with the wired parameter are outside the proved conclusions.


### Per-result verdicts

T denotes a one-based line number in the frozen TeX. The full audit follows the same order and also checks the unnumbered arguments.

| Result | T lines | Verdict | Decisive check |
|---|---|---|---|
| Theorem 1.1 | 111–154, 569–585 | **CORRECT** | The even cap gives the joint obstruction. Compactness plus the potential identity gives the weak-mass-only obstruction. |
| Theorem 2.1 | 196–221, 443–769 | **CORRECT** | Confinement, finite-ball identification, strict comparison after pole cancellation and the radial collar give the entire almost sure result. |
| Theorem 2.2(1) | 226–229, 795–1104, 2257–2258 | **CORRECT** | Global tests reduce the density range, local contacts exclude the rest, and continuity treats nearby laws. |
| Theorem 2.2(2) | 230–235, 1107–1882 | **CORRECT** | Aligned comparisons and the two independent-law contact estimates prove actual straight segments. |
| Theorem 2.2(3) | 236–239, 1885–2305 | **CORRECT** | Distinct masses, a continuous curve and negligible changes in a vanishing fraction of columns give one common field. |
| Lemma 3.1 | 299–341 | **CORRECT** | Positive killed inverse, minima, reversal of a negative site and the labeled-chip radius bound justify the two notions of leastness and termination. |
| Lemma 3.2 | 343–390 | **CORRECT** | Cycle deletion works for all letters. Averaging away the discrepancies and transferring the deficit along a cardinal path gives the center drop. |
| Lemma 3.3 | 392–417 | **CORRECT** | Exterior supplies can be moved to time zero. The stopped trace and the concave distance test work even for a visit without firing. |
| Lemma 3.4 | 419–440 | **CORRECT** | The three-column integer correction adds exactly the needed negative height and dominates the collar. |
| Lemma 4.1 | 449–503 | **CORRECT** | Fourier sign, log coefficient, square summability and summability after one difference all check. |
| Proposition 4.2 | 505–567 | **CORRECT** | Large counts near far visits confine the pile. Uniform log truncation gives the limits, and the density-point argument handles the zero set. |
| Corollary 4.3 | 569–585 | **CORRECT** | Matching flux at the proposed edge and comparison after canceling the poles give homogeneous mass rigidity. |
| Proposition 5.1 | 608–684 | **CORRECT** | Column concentration is summable after the center union bound. Both scale inequalities yield $O(l^{-1/4})$ on bounded matrix sets. |
| Proposition 6.1 | 877–921 | **CORRECT** | Testing the signed ball gives $g$. The indefinite Hessians and integer and scalar shifts give both directions of the criterion. |
| Lemma 6.2 | 960–1010 | **CORRECT** | Both ceilings and all four first-positive rounds check, including the sign of the first-count adjustment. |
| Lemma 8.1 | 1334–1369 | **CORRECT** | Initial six terms plus the tail give $12909808/33480783<2/5$. |
| Lemma 8.2 | 1385–1479 | **CORRECT** | Two-way hitting gives exact maximal heights locally. Sparse disagreements would force a constant diagonal pair against the strict test. |
| Lemma 9.1 | 1616–1683 | **CORRECT** | Mixed-bit injectivity and the highest-row argument address real HV collisions. The union bound is uniform in the class. |
| Lemma 9.2 | 1686–1863 | **CORRECT** | The two counting estimates, harmonic smoothing, integration of the two recurrences and the two clean rims suffice with arbitrary collar data. |
| Lemma 10.1 | 1904–1952 | **CORRECT** | In fair HA the terminal-data base is strictly below two and all remaining factors are subexponential in the square area. |
| Lemma 10.2 | 1965–2049 | **CORRECT** | On the maximal weighted-trace plane, a noninteger entry would require too many initial bits to be prescribed on typical squares. |
| Lemma 10.3 | 2053–2142 | **CORRECT** | All 32 boxes pass. The stripe column bound and circular mean contradict equality with the constant AC limit. |
| Proposition 11.1 | 2152–2203 | **CORRECT** | The $O_{A,h}(l^{3/2})$ center-shift error is smaller than the concentration tolerance. |
| Corollary 11.2 | 2208–2264 | **CORRECT** | Coupling, global reduction of matrix differences, continuum comparison and the visits bound give exponents $1/5,1/10$. |

The unnumbered wired bounds (T156–184, 844–863), comparison and symmetries (T686–792), maximum-density energy argument (T1035–1104), aligned sides (§7), independent AB count and slope-area argument (T1482–1591), independent HV application (T1865–1882), saturation (T1891–1903) and alternative HA mean argument (T2316–2323) are **CORRECT**. I also checked all 180 internal references against 63 unique labels and all ten citation keys against the bibliography. The only specialized external continuum results invoked are [Pegden–Smart v2, Propositions 2.4 and 2.5](https://arxiv.org/pdf/1105.0111v2#page=6). Their hypotheses and the original question and attribution references are checked in SOURCES.md.

### Formal texts, checks and remaining limitations

- Alternating.lean — **CORRECT** as mathematics for all 17 statements. SHA-256 `8c7518db7c4a8c9f3233d9ea6c5eaa4acebdc8820c02056b241533c24a941388`.
- FlipStatement.lean — **CORRECT** as mathematics for all 14 statements. SHA-256 `45c3d2ab46b6b3a0fc0a1b93caaf82e64152b524bbfe3f0f958589703c0c4223`.

| Formal results by name | Verdict for each |
|---|---|
| `cap_nonneg`, `cap_even`, `sent_bound`, `horizontal_bound`, `vertical_bound`, `below_cost`, `half_plane`, `column` | **CORRECT** |
| `profile_bound`, `choose_gap`, `rad_lower`, `rad_axis`, `gap_columns`, `separation`, `no_extension`, `HV`, `AB` | **CORRECT** |
| `coeff_pos`, `factor_pos`, `factor_sq`, `weight_eq`, `paperQ_sq`, `paperQ_grid`, `paperF_eq`, `floor_grid` | **CORRECT** |
| `NativeLimit.proposed`, `no_native_limit`, `success_empty`, `measure_success`, `parameters_exist`, `first_firing` | **CORRECT** |

The individual declaration verdicts include reachability, price, floors, native scaling, unbounded subsequences, the empty event and explicit nonvacuity witnesses. These files address the HV/AB joint obstruction. Compilation, imported axioms and comparator status are **UNDECIDED** by design. No Lean or build command was run.

**Computed verification.** The six reproducible checks include an independent one-firing implementation of all 108 finite contact cases. It matched every printed round and the closed ceiling updates. All small-case tests passed, including exact enumeration of 105,566 wired transitions and checks of the HV collisions. These tests complement the proofs of the infinite-volume assertions.

**Source limitation.** All supplied hashes match the manifest. The snapshot contained only one TeX and the two Lean files. The original public TeX and cited papers were available for comparison. Byte identity with any other intended frozen TeX is **UNDECIDED**. The absent author script is unnecessary because the finite calculations were reproduced independently.

**Required repairs and remaining mathematical gap.** None for the stated theorems. The following wording edits would prevent stronger or ambiguous readings. The frozen files have been left unchanged.

1. T45–46. Say “We prove straight segments for the constant starts in HV, AB and HA.” This avoids implying their absence in AC.
2. T359–360. Say “let $v$ be the least signed supersolution.” The constant upper test $v\equiv b$ itself has zero drop. The proof correctly uses leastness.
3. T1196–1198 and T1231–1236. State at the first HA subtraction that the adjusted actual H count uses the extra one and the common baseline used in the integer test is $k^0/2$. The later paragraph already specifies this convention.
4. T2320–2322. Specify “by subharmonicity of $(47/16)(d_+)^2/2-U$ in the rescaled coordinates.” The opposite difference is superharmonic. The printed upper mean is correct.
