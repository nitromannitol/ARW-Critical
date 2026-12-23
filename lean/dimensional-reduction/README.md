# Dynamic dimensional reduction in the Abelian sandpile, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/dimensional-reduction.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/dimensional-reduction.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/dimensional-reduction-comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/dimensional-reduction-comparator.yml)

A formalization in Lean 4 with Mathlib of the paper

> Ahmed Bou-Rabee,
> [*Dynamic dimensional reduction in the Abelian sandpile*](https://arxiv.org/abs/2009.05968),
> Communications in Mathematical Physics 390 (2022), 933–958,
> [doi:10.1007/s00220-022-04322-z](https://doi.org/10.1007/s00220-022-04322-z),

and of further results on open problems of that paper.

**The model.** A sandpile puts an integer number of chips on each site of a cube of side `N` in the
lattice `ℤᵈ`. A site with at least `2d` chips is unstable: it topples by sending one chip to each
of its `2d` neighbours, and chips sent off the cube are lost. All unstable sites topple at once, in
rounds, until none is left. The *odometer* of a site counts how often it has toppled, up to a given
round or in the end.

**The question.** Start with `2d` chips on every site. Simulations show that the middle slice of
the `d`-dimensional process is exactly the `(d−1)`-dimensional process, at every round, and that
near a corner the process on a large cube is exactly the process on a smaller cube for a long time.
The first pattern is the dimensional reduction conjecture of Fey, Levine and Peres (2010) on the
hypercube.

**What is proved.** Both patterns, for every dimension `d ≥ 2` and every side length `N ≥ 1`:
this is Theorem 1.1 of the paper, and Lean proves every numbered result of the corrected paper.
[Further results](#further-results-on-open-problems) concern open problems of the paper and a point
source in the plane. Each of them answers less than the problem it is about.

This folder continues the repository [Dynamic-Dimensional-Reduction](https://github.com/nitromannitol/Dynamic-Dimensional-Reduction), which holds the
formalization of the paper without the further results. The corrected edition, with its figures,
is there, in the folder `paper/corrected-arxiv`.

> **AI-generated texts, unverified**, for the further results only.
> *Self-similarity for every constant surplus in parallel toppling on cubes* (Problem 1.2);
> *Full-dimensional regions of exact terminal reduction on the hypercube* (Problem 1.3);
> *Unbounded pure second differences on square sandpiles with initial heights zero and four*
> (Problem 1.4);
> *An exterior interval of exact dimensional reduction for the planar point-source sandpile*
> (point source).
> Produced with AI agents run by A. Bou-Rabee. Versions of 20 December 2026.
> The texts are in this repository: [self-similarity](../../supplementary/abelian-sandpile/self-similarity.pdf), [codimension-zero](../../supplementary/abelian-sandpile/codimension-zero.pdf), [bounded-data](../../supplementary/abelian-sandpile/bounded-data.pdf), [exterior-axis](../../supplementary/abelian-sandpile/exterior-axis.pdf).

AI models wrote these texts, and no person has verified their proofs. AI agents directed by Ahmed
Bou-Rabee wrote the Lean statements and proofs of the further results, and the Lean kernel checks
every proof in this folder.

## The theorem of the paper

Let `C_N^{(d)} ⊂ ℤᵈ` be the cube of side `N`. The *odometer* `v_t^{(d,N)}(x)` counts the
topplings at `x` up to time `t`, and `v_∞^{(d,N)}` is its final value; the process stops after
finitely many rounds. The sandpile at time `t` is `s_t = s_0 + Δv_t`, with `Δ` the graph Laplacian
of the cube. The process is invariant under the symmetries of the cube, so it is determined by its
values on the fundamental domain `S_M^{(d)} = {x : M ≥ x_1 ≥ ⋯ ≥ x_d ≥ 1}`, where `M = ⌈N/2⌉`.

Let `N ≥ 1`, `d ≥ 2`, `M = ⌈N/2⌉`, and let `v_t^{(d,N)}` be the odometer of
`s_0 ≡ 2d`.

**Theorem 1.1.**

1. For every `t ≥ 1` and `x ∈ S_M^{(d−1)}`, `v_t^{(d,N)}(x, 1) = v_t^{(d−1,N)}(x)`. If every
   coordinate of `x` is at least `2`, then `v_∞^{(d,N)}(x, 2) = v_∞^{(d−1,N)}(x)`.
2. For every `j < M`, every `t ≤ τ_j` and every `x ∈ S_M^{(d)}` whose coordinates all exceed
   `M − j`, `v_t^{(d,N)}(x) = v_t^{(d,2j)}(x − (M − j))`. Here `τ_j` is the first time `t ≥ 1`
   at which some site of the inner boundary of `C_{2j}^{(d)}` has `v_t^{(d,2j)} ≥ j`, and
   `τ_j = ∞` if there is none.

**Corollary 1.1.** Let `s_t^{(d,N)} = 2d + Δv_t^{(d,N)}`, with final value `s_∞^{(d,N)}`.

1. For every `x ∈ S_M^{(d−1)}` whose coordinates are all at least `2`,
   `s_∞^{(d,N)}(x, 1) = s_∞^{(d−1,N)}(x) + 2`.
2. For every `j < M`, every `t ≤ τ_j` and every `x ∈ S_M^{(d)}` whose coordinates all exceed
   `M − j + 1`, `s_t^{(d,N)}(x) = s_t^{(d,2j)}(x − (M − j))`.

Section 3 shows that dimensional reduction fails for `s_0 ≡ 2d + (d − 1)` on the cube of side
`2`, and computes the odometer for this initial condition on the cube of side `4`. The proof of Theorem 1.1 is one induction over dimension,
side length and time, which carries along the regularity estimates of Proposition 4.1.

## Further results on open problems

Fourteen further statements are proved. None takes a hypothesis beyond those written in its Lean
statement. The problem numbers are those of Section 1 of the paper. Below, `M = ⌈N/2⌉`, `T_j = j(j+1)/2`, and coordinates of a
folded site run from `1` at the middle to `M` at the edge. Each result answers less than the
problem it is about, and says so.

**Terminal reduction near a face (Problem 1.3, for the terminal state from `s_0 = 2d`, on a fixed
region near the centres of the faces).** For every `d ≥ 2` there is `c > 0` such that
for all large `N`, at every site of the region `M + 1 − x_1 + Σ_{i≥2} (x_i − 1) ≤ cM`, and at its
images under the symmetries of the cube, the final odometer in dimension `d` equals that in
dimension `d − 1` after deleting a coordinate transverse to the face. The common value is
`T_M − T_{x_1−1}`, and the final height is `2d − 1`, which is `2` more than in dimension `d − 1`.
The region has at least `c′N^d` sites. This is about the final state on this region, not on the
whole cube.

**The same region during toppling (Problem 1.3).** Let `x` be a folded site. Let `d ≥ 2` and let
`s ≤ r` be the two smallest of the distances `M + 1 − x_i` to the exterior, counted with repetition.
If `r = M`, the
odometer at `x` equals the one-dimensional one at distance `s` at every round. Otherwise the first
round at which they differ is `r² + r − s + 2`; they can agree again later. For `c < 1/10` and
large `N` the reduction by one dimension holds on the region up to round `⌊M²/2⌋`, for odometers
and heights. In the square, the odometer at a folded site `x` equals the one-dimensional odometer
after deleting coordinate `j` at every round if and only if `x_j = 1`. This compares odometers
only, not heights. Nothing is claimed for later rounds on the region.

**Second differences for bounded data (Problem 1.4).** The general bound asked for in the first
sentence of the problem is false. For the data `b + 4·1{|x| > |y|}` on the square of side
`2L − 1`, the second differences of the final odometer at the centre are at least
`log L / 16 − b/2` in one direction and at most `−log L / 16 + (3 − b)/2` in the other, for all
`L ≥ 2` and `b ≥ 0`. So in the plane no bound is uniform in the size and the time for data
bounded by a constant. The second sentence of the problem, `s_0 ≡ 4` with bounds `−3` and `2`,
is not addressed and stays open. Constant data, and data symmetric
under exchange of the axes, are not treated.

**Self-similarity for `2d + k` chips (Problem 1.2).** Let `s_0 ≡ 2d + k`, with `d ≥ 1`, `k ≥ 0`
and `1 ≤ j < M`. At the folded sites `x` with all coordinates above `M − j`, the odometer on side
`N` equals the odometer on side `2j` at `x − (M − j)`, up to and including the first round at
which some site of the inner boundary of the cube of side `2j` has toppled at least `j` times.
Only the self-similarity clause of the problem is proved; dimensional reduction for `2d + k`
stays open.

**A point source in the plane.** With `2d − 2` chips everywhere and `n` more at the origin, there
are `0 < λ < 1` and `C` such that for every `n ≥ 1` some `m ≥ 1` makes all but at most `C` sites
`x` of the axis with `λ·rad < |x| ≤ rad` satisfy `σ_{n,2}(x, 0) = 2 + σ_{m,1}(x)`. Here
`σ_{n,d}` is the final configuration, and `rad` is the radius of the smallest cube containing the
sites whose final height under `σ_{n,2}` differs from the background; the set of sites with
positive height, named in the 2010 paper, is unbounded in the plane, where the background is `2`.
The final heights exist and differ from the background at finitely many sites (`d = 1, 2`), the
radius is unbounded, and there are `ε ∈ (0,1)` and `R` such that, for every `n` with `rad ≥ R`,
`σ_{n,2}(x, 0) = 3` for all `x` with `(1 − ε)·rad < |x| ≤ rad`, except possibly at one pair
`x = ±p`.
This is the case `d = 2` of the dimensional reduction conjecture of Fey, Levine and Peres (2010,
arXiv:0901.3805) for a point source, where, unlike the hypercube above, `n` chips stand at the
origin of the whole lattice on the background `2d − 2`; `d ≥ 3` stays open.

## The theorems in Lean

The main theorems are in [`DimRed/MainTheorems.lean`](DimRed/MainTheorems.lean), with every
other numbered result. Their only hypotheses are the ranges of `N`, `d`, `j`, `t` and `x` above.

| Paper | Lean declaration |
| --- | --- |
| Theorem 1.1(i), first display | `DimRed.dimensional_reduction` |
| Theorem 1.1(i), second display | `DimRed.terminal_dimensional_reduction` |
| Theorem 1.1(ii) | `DimRed.self_similarity` |
| Corollary 1.1(i) | `DimRed.sandpile_dimensional_reduction` |
| Corollary 1.1(ii) | `DimRed.sandpile_self_similarity` |

How to read the statements:

- The odometer of `s_0 ≡ 2d` is `DimRed.odoUnif d N t`, a function on all of `ℤᵈ` that vanishes
  off the cube.
- The fundamental domain `S_M^{(d)}` is `DimRed.inSimplex d (DimRed.sideHalf N)`, with
  `DimRed.sideHalf N = ⌈N/2⌉`.
- In part 1 the dimension is written `d + 1` with `d ≥ 1`, and the point `(x, 1)` is
  `Fin.snoc x 1`.
- The final odometer `DimRed.odoInfUnif` is the supremum of `v_t` in `ℕ∞`, and `τ_j` is the
  infimum `DimRed.toppleTime d j` in `ℕ∞`.
- The sandpiles `DimRed.Corrected.pile` and `DimRed.Corrected.terminalPile` are functions on the
  sites of the cube. The final sandpile reads `v_∞` through `ENat.toNat`. This loses nothing,
  because `v_∞` is finite at every site (`DimRed.terminal_odometer_finite`).

### All numbered results

The table lists each numbered result of the corrected edition with the Lean declaration that
proves it. Proposition 4.1 has five clauses, and Lemma 4.1 has two parts. Lemmas 4.1 and 5.1
are new in the corrected edition: Lemma 4.1 is a remark of the published paper, which cites it
from the literature, and Lemma 5.1 is used in the proof of Proposition 4.1.

| Paper | Lean declaration | Content |
| --- | --- | --- |
| Theorem 1.1(i) | `DimRed.dimensional_reduction` | The centre slice of the `d`-dimensional odometer is the `(d−1)`-dimensional odometer at every time. |
| Theorem 1.1(i) | `DimRed.terminal_dimensional_reduction` | The final odometers agree on the next layer. |
| Theorem 1.1(ii) | `DimRed.self_similarity` | Near a corner, the odometer on the cube of side `N` equals that on the cube of side `2j` up to `τ_j`. |
| Corollary 1.1(i) | `DimRed.sandpile_dimensional_reduction` | Dimensional reduction of the final sandpile. |
| Corollary 1.1(ii) | `DimRed.sandpile_self_similarity` | Self-similarity of the sandpile up to `τ_j`. |
| Lemma 2.1 | `DimRed.pt_ind_lemma` | `v_{t+1}(x) = max(0, ⌊(s_0(x) + Σ_{y∼x} v_t(y))/2d⌋)` for `s_0 ≤ 4d − 1`. |
| Lemma 2.2 | `DimRed.parabolic_comparison` | Parabolic least action principle: the odometer lies below every nonnegative function that vanishes off the cube and satisfies the parabolic inequality. |
| Lemma 2.3 | `DimRed.symmetry_lemma` | For a symmetric initial sandpile, the odometer is invariant under the symmetries of the cube and equals the process `v^S` on the fundamental domain. |
| Lemma 2.4 | `DimRed.general_difference_comparison` | A bound on differences of the odometer that holds initially and on the boundary holds at all later times. |
| Corollary 2.1 | `DimRed.axis_monotonicity` | For a constant initial sandpile, the odometer does not increase along elementary axis moves. |
| Corollary 2.2 | `DimRed.derivative_bound` | A bound `v_∞ ≤ kM` at the corner gives `v_t(x) − v_t(x + e_j) ≤ k x_j`. |
| Lemma 2.5 | `DimRed.topple_limit` | The largest increase of the odometer over `j` steps does not grow with time. |
| Proposition 3.1 | `DimRed.no_reduction_at_critical_dimension` | For `s_0 ≡ 2d + (d_0 − 1)` on the cube of side `2`, the final odometer is `1` in dimension `d_0` and `2` in dimension `d_0 − 1`. |
| Lemma 3.1 | `DimRed.radial_laplacian` | The Laplacian in the radial coordinate on the cube of side `4`. |
| Proposition 3.2 | `DimRed.base_case` | The explicit odometer on the cube of side `4` for `s_0 ≡ 2d + (d − 1)`: the firing block and the ripple. |
| Proposition 4.1, self-similarity | `DimRed.base_dimension_consistency` | `v_t^{(M)}(x) = v_t^{(j)}(x − (M − j))` for `t ≤ τ_j` and `x > M − j`. |
| Proposition 4.1, weak facet compatibility | `DimRed.base_dimension_weak_compatibility` | If `v_t(x, 1, 1) = v_t(x, 2, 1) + 1`, the site `(x, 1, 1)` does not topple at the next step. |
| Proposition 4.1, strong derivative bound | `DimRed.base_dimension_strong_derivative` | `v_t(x, 1, 1) − v_t(x, 3, 1) ≤ 2` in the regular range of times. |
| Proposition 4.1, strong facet compatibility | `DimRed.base_dimension_strong_compatibility` | If `v_t(x, 1, 1) = v_t(x, 2, 1) + 1`, at the next step `(x, 1, 1)` does not topple and `(x, 2, 1)` topples, in the regular range. |
| Proposition 4.1, strong topple control | `DimRed.base_dimension_strong_topple` | For `t ≥ τ_{M−1}`, `v_{t+2} − v_t ≤ 1` on the fundamental domain. |
| Lemma 4.1, profile | `DimRed.one_terminal_profile` | In dimension one, `v_∞(x) = (M(M+1) − x(x−1))/2` for `1 ≤ x ≤ M`. |
| Lemma 4.1, difference | `DimRed.one_terminal_derivative` | In dimension one, `v_∞(x) − v_∞(x+1) = x` for `1 ≤ x ≤ M`. |
| Lemma 5.1 | `DimRed.strict_head_facet` | On `{1,…,M}ᵈ` with `s_0 ≡ 2d`, `v_t(x) − v_t(x + 2e_k) ≤ 2x_k` when `x_k` is not the largest coordinate, and a firing conclusion when `x_k = 1`. |

In the rows for Proposition 4.1, `(x, a, 1)` is the point `(x_1, …, x_i, a, 1, …, 1)` with all
`x_l ≥ 2`. [`CORRESPONDENCE.md`](CORRESPONDENCE.md) gives the lines and labels of the corrected
edition that each statement follows.

### The further results

They are written out in [`DimRed/Later/Statements.lean`](DimRed/Later/Statements.lean), and
`DimRed.Later.allStatements` is their conjunction.

| Result | Lean declarations in `DimRed.Later` |
| --- | --- |
| Terminal reduction near a face | `codimZeroTerminal_closed`, `codimZeroAllFaces_closed`, `regionLarge_closed` |
| The same region during toppling | `firstDeviation_closed`, `dynamicRegion_closed`, `squareOnlyCentral_closed` |
| Second differences | `boundedDataDiff_closed`, `secondDiffUnbounded_closed`, `boundedSecondDiffFalse_closed` |
| Self-similarity | `selfSimilarityAll_closed`; `tau_eq_innerBoundary`: the hitting time is that of the whole inner boundary |
| Point source | `pointSourceFinite_holds`, `radUnbounded_closed`, `outerAxis_closed`, `dimReductionBookTwo_closed` |

## Corrections

The Lean statements follow a corrected edition of the arXiv v2 source,
[`paper/corrected-arxiv/dimred-corrected-arxiv.tex`](https://github.com/nitromannitol/Dynamic-Dimensional-Reduction/blob/93f9348ce6392ae733918b754f41c5dce1f90acb/paper/corrected-arxiv/dimred-corrected-arxiv.tex).
It makes 25 changes, C01 to C25, listed with the published text, the corrected text and the
reason in its final section, "Corrections to the published version". The unmodified arXiv v2
source is [`paper/dimred-arxiv.tex`](https://github.com/nitromannitol/Dynamic-Dimensional-Reduction/blob/93f9348ce6392ae733918b754f41c5dce1f90acb/paper/dimred-arxiv.tex).

- **C01** makes explicit the quantifier in the hitting time `τ_j` of Theorem 1.1(ii): "for some
  site" of the inner boundary. Theorem 1.1 and Corollary 1.1 are otherwise as published.
- Seven corrections change the statement of a numbered result: C02 (Lemma 2.1), C06
  (Lemma 2.4), C08 (Corollary 2.1), C13 (Proposition 3.2) and C15, C16, C17 (Proposition 4.1).
- C04 and C12 correct definitions: the process `v^S` of Lemma 2.3 and the block edges `a_t` of
  Section 3.
- C21 turns the one-dimensional profile, a remark of the published paper, into Lemma 4.1 with
  its proof.
- Eleven corrections change proofs only, and three add labels.

## What is covered and what is not

- **The cube.** The cube of side `N` is `[1 − ⌊N/2⌋, ⌈N/2⌉]ᵈ`, so odd and even `N` are covered,
  and every function is `0` off it. As in the paper, Sections 2.5 to 5 work on even cubes
  `N = 2M`. Theorem 1.1 and Corollary 1.1 are proved for every `N ≥ 1`.
- **The initial condition.** The odometer is `v_0 = 0`, `v_{t+1} = v_t + 1{s_0 + Δv_t ≥ 2d}`.
  Theorem 1.1, Corollary 1.1 and Proposition 4.1 use `s_0 ≡ 2d`. The lemmas of Section 2 are
  stated for integer initial sandpiles that are bounded by `4d − 1`, symmetric or constant, as
  each lemma requires. Section 3 uses `s_0 ≡ 2d + (d − 1)` and `2d + (d_0 − 1)`.
- **Open problems.** Section 1 of the paper lists open problems. They are not settled here
  beyond [the further results](#further-results-on-open-problems). The figures are not
  formalized.

## Checking the proofs

<!-- STATUS-BEGIN (generated by python3 -m leanform_tools.sync_docs) -->

Status: **29 statements in `ledger/manifest.yaml`: 29 proved.**  The 29 proved statements have complete proofs whose axiom closures contain no `sorryAx`.  These
counts are generated from `ledger/manifest.yaml` by
`python3 -m leanform_tools.sync_docs`, which fails when they disagree with it.

<!-- STATUS-END -->

The 29 statements are the 23 numbered statements above and six that characterize the
definitions they use.

- **No `sorry`.** The library `DimRed/` has none, and the build emits no warning. The eight
  comparator challenges under [`DimRedAudit/`](DimRedAudit/) contain 25 intentional `sorry`s,
  one per challenge theorem, which the matching solutions prove.
- **Standard axioms only.** [`DimRed/Meta/AxiomsAudit.lean`](DimRed/Meta/AxiomsAudit.lean)
  prints the axioms of every result of `DimRed/MainTheorems.lean`, of the six definitional
  statements, of the fourteen further results and of the three results of
  `DimRed/Later/TauBoundary.lean`. [`scripts/check_axioms.py`](scripts/check_axioms.py) requires exactly `propext`,
  `Classical.choice` and `Quot.sound` for each of them. [`CERTIFICATE.md`](CERTIFICATE.md)
  records the axiom closures of the statements in the ledger.
- **Independent check of the statements.** Eight comparator pairs in [`DimRedAudit/`](DimRedAudit/)
  restate Theorem 1.1, Corollary 1.1, the five clauses of Proposition 4.1 and the fourteen
  further results, with the finiteness of the terminal odometer, over definitions rebuilt from
  mathlib alone. [leanprover/comparator](https://github.com/leanprover/comparator)
  checks each pair with the Lean kernel and the nanoda kernel. The results of Sections 2 and 3
  and Lemmas 4.1 and 5.1 have no comparator pair.
- **Statement hashes.** The text of every statement in `DimRed/Frozen/` and the corrected
  edition are fixed by their SHA-256 in [`ledger/manifest.yaml`](ledger/manifest.yaml).
  `python3 tools/verify.py` checks the hashes, the correspondence with the paper and the axiom
  closures, once the corrected edition is fetched (see [Building](#building)).
- **Continuous integration.** The [CI workflow](https://github.com/nitromannitol/ARW-Critical/actions/workflows/dimensional-reduction.yml) builds the library with no warnings,
  checks the axiom reports and runs `tools/verify.py`. The
  [comparator workflow](https://github.com/nitromannitol/ARW-Critical/actions/workflows/dimensional-reduction-comparator.yml) runs the comparator on the eight pairs. Both run when this folder changes and can also be
  started by hand.

The library has 185 Lean files with 32,958 lines (`DimRed.lean` and `DimRed/`), built on
mathlib and Lattice-Probability.

## Building

Install [elan](https://github.com/leanprover/elan). The toolchain is pinned in
[`lean-toolchain`](lean-toolchain), and Lake fetches the dependencies. Run these commands in
`lean/dimensional-reduction/`.

```bash
lake exe cache get                   # prebuilt Mathlib
lake build                           # the library
lake build DimRed.Meta.AxiomsAudit   # print the axioms of every result
lake build DimRedAudit               # the comparator challenges and solutions
python3 scripts/fetch_paper.py       # the TeX file that tools/verify.py reads
```

Lattice-Probability has no prebuilt cache, so the first build compiles it as well as the library.
It is a public repository, pinned in [`lake-manifest.json`](lake-manifest.json):

- Lattice-Probability: `https://github.com/nitromannitol/Lattice-Probability` at
  `0b1a0e62b55d566151dbef3fe9e99c594930e967`.

The toolchain is Lean `v4.35.0-rc2`, with mathlib at `065356127b1dc0016f66b7283ce0ce2c4055aa55`.
`import DimRed` loads the main theorems and what they use.

`python3 tools/verify.py` runs the checks of this folder. It needs Python 3.10 or newer and PyYAML
(`python3 -m pip install -r tools/requirements.txt`). The check needs the TeX file of the corrected
edition, which is not in this folder; `scripts/fetch_paper.py` fetches it from the original
repository at a fixed commit and checks its SHA-256. Comments in the Lean files name it by its old
path `paper/corrected-arxiv/dimred-corrected-arxiv.tex`; the script puts it there.

## Running the comparators

Each pair `DimRedAudit/<X>/`, for `<X>` one of `DimensionalReduction`, `SelfSimilarity`,
`Sandpile`, `Regularity`, `CodimensionZero`, `BoundedData`, `SelfSimilarityGeneral` and
`PointSource`, has a configuration `comparator.json`. It permits exactly
`propext`, `Classical.choice` and `Quot.sound` and enables the nanoda kernel. Build
`leanprover/comparator`, `lean4export`, `nanoda` and `landrun` at the revisions pinned in
[`dimensional-reduction-comparator.yml`](../../.github/workflows/dimensional-reduction-comparator.yml), then run from this
folder

```bash
COMPARATOR_LANDRUN=<landrun> COMPARATOR_LEAN4EXPORT=<lean4export> COMPARATOR_NANODA=<nanoda_bin> \
  lake env <comparator>/.lake/build/bin/comparator DimRedAudit/<X>/comparator.json
```

which prints `Your solution is okay!`. [`DimRedAudit/README.md`](DimRedAudit/README.md) describes
the pairs.

## Layout

```text
DimRed.lean             the root module
DimRed/
  MainTheorems.lean     every numbered result, stated in full
  Frozen/               one statement per file: Main/, Prelim/, BaseCase/, Regularity/, Definitions/
  Support/              the definitions and the proofs
  Later/                the further results: statements and proofs
  Meta/                 AxiomsAudit.lean
DimRedAudit/            the comparator challenges, solutions and bridges
paper/                  not in the repository: scripts/fetch_paper.py puts a TeX file here
ledger/                 the statement manifest and the readings of the clauses
CORRESPONDENCE.md       the statements and the lines of the corrected edition they follow
ASSUMPTIONS.md          the cited results assumed (none)
CERTIFICATE.md          the axiom closures and statement hashes
scripts/                the axiom check and the script that fetches the corrected edition
tools/                  verify.py and the checker package it runs
```

The TeX sources of the [corrected edition](https://github.com/nitromannitol/Dynamic-Dimensional-Reduction/blob/93f9348ce6392ae733918b754f41c5dce1f90acb/paper/corrected-arxiv/dimred-corrected-arxiv.tex)
and of the [unmodified arXiv v2](https://github.com/nitromannitol/Dynamic-Dimensional-Reduction/blob/93f9348ce6392ae733918b754f41c5dce1f90acb/paper/dimred-arxiv.tex)
are in the original repository.

## How this was made

The Lean code was written with AI assistance, using models from Anthropic (Claude) and OpenAI
(GPT), and DeepSeek models for auxiliary proof search, under the direction of Ahmed Bou-Rabee.
Every proof is checked by the Lean kernel. The changes of the corrected edition, its corrections
section and its new proofs were also drafted with these models and checked by the author of the
paper; the corrected edition ends with a statement on the use of artificial intelligence.

For the further results, AI agents directed by Ahmed Bou-Rabee wrote the Lean statements and
proofs in `DimRed/Later/`, using models from Anthropic (Claude). The texts on Problems 1.2, 1.3 and 1.4
and on the point source were written by AI models and have no author. No text of the further
results is posted, and no person has yet compared their Lean statements with the texts. The models and tools are listed in [`formalization.yaml`](formalization.yaml), following
the [mathlib-initiative](https://github.com/mathlib-initiative/formalization.yaml) standard.

## Author

The Lean code and the arXiv paper are by **Ahmed Bou-Rabee**. The texts of the further results on
Problems 1.2, 1.3 and 1.4 and on the point source were written by AI models and have no author. To cite the development, use
[`CITATION.cff`](CITATION.cff).

This formalization is built on [Lean 4](https://lean-lang.org),
[Mathlib](https://github.com/leanprover-community/mathlib4) and the library
[`Lattice-Probability`](https://github.com/nitromannitol/Lattice-Probability).

## License

The Lean library, software and documentation are distributed under the
[Apache License 2.0](LICENSE). Cited third-party works and dependencies retain their own licenses.
