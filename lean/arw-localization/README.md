# The subcritical odometer of activated random walk: local approximation and central limit theorem, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-localization.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-localization.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-localization-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-localization-comparator.yml)

A Lean 4 formalization, with Mathlib, of the main theorem of this text **in every dimension `d ≥ 1`**:

> **AI-generated text, unverified.** *A subcritical odometer central limit theorem for activated random walk.*
> Produced with AI agents run by A. Bou-Rabee. Version of 13 December 2026.
> [PDF](../../results/07-subcritical-behavior/localization.pdf) ·
> [source](../../results/07-subcritical-behavior/localization.tex)

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

Activated random walk is a system of particles on `ℤ^d` that jump at random, fall asleep when alone, and wake each
other. Below a critical density every site is left by only finitely many jumps. The theorem says that the number of
jumps from a site is determined, up to a very small error, by what happens near that site. It also says that the sum of
these numbers over a large box has Gaussian fluctuations. Nothing is assumed: the Lean theorem has no hypotheses beyond
`d ≥ 1`, a positive sleep rate and a positive density below the critical one.

This folder also proves the case `d = 1` of the theorems of [`arw-spread`](../arw-spread) and
[`sandpile-spread`](../sandpile-spread), whose own statements have `d ≥ 2`; see
[The spread theorems in every dimension](#the-spread-theorems-in-every-dimension).

## The theorem

**The model.** An active particle on `ℤ^d` jumps to a uniformly chosen nearest neighbor at rate 1. When it is alone on
its site, it also falls asleep at rate `λ > 0`. A sleeping particle does not move, and it wakes when another particle
arrives.

**Stacks of instructions.** Lean uses an equivalent description without a clock. Every site carries an independent
sequence of instructions. Each instruction is a sleep with probability `λ/(1+λ)`, and otherwise a jump to a uniformly
chosen neighbor. A site with an active particle uses its next instruction. To *stabilize* a set of sites is to use
instructions there until no active particle is left in it; the numbers used do not depend on the order.

**The odometer.** Start with independent Poisson numbers of active particles of mean `p`, one number at each site. Let
`u(x)` be the number of jumps from `x` when all of `ℤ^d` is stabilized. For a finite set `B` let `u_B(x)` be the number
of jumps from `x` when only `B` is stabilized and particles are removed when they leave it.

**The threshold.** Call a mean `p` *fixating* if `u(0)` is almost surely finite. The fixation threshold `ρ_c` is the
supremum of the fixating means. It is positive.

Let `d ≥ 1`, `λ > 0` and `0 < p < ρ_c`, and let `B_R(x)` be the box of radius `R` around `x`, with `B_R = B_R(0)`. The
theorem states:

* **Finiteness.** Almost surely `u(x)` is finite for every `x`, and `u(x)` has a finite second moment.
* **Local approximation.** `‖u(x) − u_{B_R(x)}(x)‖₂ ≤ C exp(−c R^β)` for every `x` and every integer `R ≥ 1`, where
  `‖·‖₂` is the norm of `L²`.
* **Variance.** The series `σ² = Σ_z Cov(u(0), u(z))` converges absolutely, `0 < σ² < ∞`, and
  `Var(Σ_{x ∈ B_R} u(x)) / |B_R|` tends to `σ²`.
* **Central limit theorem.** `|B_R|^(−1/2) Σ_{x ∈ B_R} (u(x) − E u(x))` converges in law to the centered Gaussian of
  variance `σ²`.

The exponent `β > 0` depends only on `d`. The constants `C` and `c > 0` depend on `d`, `λ` and `p`. The text asks these
two questions itself: how fast `u_{B_R(x)}(x)` converges to `u(x)`, and whether sums of `u` satisfy a central limit
theorem.

## The main theorems in Lean

The statement is `LocalizationAll` in [`SpreadLine/Statements.lean`](SpreadLine/Statements.lean), in the namespace
`SpreadLine`. The proof is `localizationAll_holds` in [`SpreadLine/Main.lean`](SpreadLine/Main.lean). Its conclusions are
those of the structure `Conclusions` of [`Localization/Statements.lean`](Localization/Statements.lean), in the namespace
`ArwLocalization`. The statement `ArwLocalization.LocalizationARW` of that file, with `2 ≤ d`, is the special case
`ArwLocalization.localizationARW_holds`.

| Theorem 1.1 of the text | Part of the Lean statement |
| --- | --- |
| `u(x)` is finite and has a second moment | `Conclusions.finite`, `Conclusions.memLp` |
| local approximation | `Conclusions.local_approx` |
| absolute convergence of the series, `0 < σ² < ∞` | `Conclusions.clt`, first three parts |
| limit of the normalized variances | `Conclusions.clt`, fourth part |
| convergence in law to the Gaussian | `Conclusions.clt`, fifth part, tested on bounded continuous functions |

```lean
/-- `u(x)`, the number of jumps from `x`, as a real number (`0` on the null set where infinite). -/
noncomputable def uInf (d : ℕ) (ω : Stacks d) (x : Site d) : ℝ :=
  ((ArwSpread.jumpsInf d ω x).toNat : ℝ)

/-- `u_{B_R(x)}(x)`. -/
noncomputable def uBox (d R : ℕ) (ω : Stacks d) (x : Site d) : ℝ :=
  ((ArwSpread.jumpsV d (ArwDensity.shift d x (box d R)) ω x).toNat : ℝ)

/-- `|B_R|^{-1/2} ∑_{x ∈ B_R} (u(x) - E u(x))`. -/
noncomputable def normSum (d : ℕ) (lam : ℝ) (p : ℝ≥0) (R : ℕ) (ω : Stacks d) : ℝ :=
  (∑ x ∈ box d R, (uInf d ω x - ∫ ω', uInf d ω' x ∂stackMeasure d lam p))
    / Real.sqrt ((box d R).card : ℝ)
```

```lean
def LocalizationAll : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ β : ℝ, 0 < β ∧
    ∀ (lam : ℝ), 0 < lam → ∀ p : ℝ≥0, 0 < p → p < rhoC d lam →
      ArwLocalization.Conclusions d lam p β
```

How to read the statement:

* `Conclusions` is the structure with the four fields `finite`, `memLp`, `local_approx` and `clt` of the table above.
* `stackMeasure d lam p` is the joint law of the Poisson numbers and the independent stacks.
* `box d R` is `{-R, ..., R}^d`.
* `ArwSpread.jumpsV d V` counts the jumps in the stabilization of `V`, and `ArwSpread.jumpsInf` is its value on `ℤ^d`.
* `rhoC` is defined from finite boxes. Stabilize the box `{-n, ..., n}^d` from Poisson numbers of mean `r`, and count
  the instructions used at the origin. If these counts are tight in `n`, then `r` is fixating in the Lean sense; `rhoC`
  is the supremum of such `r`.
* The two definitions of the threshold agree. This is `ArwDensity.fixates_iff_odometer_lt_top` in
  [`arw-density`](../arw-density/ArwDensity/StationaryDensity.lean).
* That `0 < ρ_c`, so that there are densities below it, is part of `SpreadLine.spreadARWAll_holds`.

## All numbered results

The numbers are those of the PDF. Names beginning with `ArwLocalization` or `SpreadLine` are in this folder. The others
are in
[`arw-spread`](../arw-spread), [`arw-point-source`](../arw-point-source) (`ArwPoint`),
[`arw-thermodynamic`](../arw-thermodynamic), [`arw-stacks`](../arw-stacks) and
[`arw-monotonicity`](../arw-monotonicity).

The Lean statements are not word for word those of the text, and no person has compared them. The column "Content" says
where they are known to differ. An asterisk marks a theorem that takes other statements as hypotheses. All of these are
proved, and the files `Main.lean` supply them.

| Text | Lean declaration | Content |
| --- | --- | --- |
| Theorem 1.1 | `SpreadLine.localizationAll_holds` | the main theorem, `d ≥ 1` |
| Lemma 2.1 | `ArwStacks.GreenBasic_holds` | bounds on the Green function of a finite set; `d ≥ 2`. The bound on the exit time in continuous time and the formula in dimension one are not stated |
| Lemma 2.2 | `ArwStacks.HarmDiff_holds` | differences of order `j` of discrete harmonic functions, on cubes of side at least `4 · 2^(j−1)`; the text has side at least 4 |
| Lemma 2.3 | `ArwPoint.walkConc_holds` | concentration of visit counts of independent walks; `d ≥ 1`, deterministic starting numbers. The Poisson case is not stated |
| Lemma 3.1, existence | `ArwStacks.LeastExists_holds` | the equation for the jump counts has a least solution |
| Lemma 3.1, monotonicity | `ArwStacks.LeastMonotone_holds` | the least solution increases with the source |
| Lemma 3.1, restriction | `ArwStacks.LeastRestrict_holds` | the least solution on a subset, with the arrivals from outside as source |
| Lemma 3.1, bijection | `ArwStacks.ShiftBijection_holds`* | shifting the stacks by the solution carries one conditioned law to the other |
| Lemma 3.1, inverse | `ArwStacks.InverseEquation_holds` | the negative of the jump counts solves the equation for the shifted stacks |
| Lemma 3.1, freshness | `ArwStacks.FreshDirections_holds`* | the unused instructions stay independent and fresh |
| Lemma 3.1, normalization | `ArwStacks.SelectionProb_holds` | the conditioning event has probability `det(I − P)`, which is positive |
| Lemma 3.1, subsets | `ArwStacks.Heredity_holds` | the second conditioning event passes to subsets |
| Lemma 3.1, terminal law | `ArwStacks.TerminalLawARW_holds` | the final configuration has the law reached from one particle per site |
| Lemma 3.2 | `ArwStacks.MeanJumps_holds` | the mean of the jump counts in terms of the Green function |
| Lemma 3.3, termination | `ArwStacks.PopStops_holds` | removal of cycles stops almost surely |
| Lemma 3.3, uniqueness | `ArwStacks.PopUnique_holds` | its result does not depend on the order |
| Lemma 3.3, law | `ArwStacks.PopLaw_holds` | the remaining stacks have the conditioned law and are independent of the numbers removed |
| Lemma 3.3, tail | `ArwStacks.PopTail_holds` | the law of the number removed at one site |
| Lemma 3.3, comparison | `ArwStacks.PopCompare_holds` | the solutions before and after the removal |
| Lemma 3.4 | `ArwStacks.InverseEstimate_holds` | the solution is close to its mean given the final configuration, for a symmetric walk on a finite network |
| Proposition 3.5 | `ArwStacks.TestARW_holds` | the test on disjoint cubes |
| Lemma 3.6 | `ArwStacks.PotentialNet_holds` | a finite net of configurations in the norm of potentials |
| Lemma 3.7 | `ArwStacks.GoodScale_holds` | quadratic approximation of a potential on many cubes of some scale |
| Theorem 3.8 | `ArwThermodynamic.densityTheoremAll` | concentration of the stationary density on cubes, `d ≥ 1`. The limit is stated to be `ρ_c`, which the text identifies later |
| Proposition 4.1 | `ArwPoint.highARW_holds` | high jump counts on a cube. **Weaker than the text**, see [Scope](#scope) |
| Lemma 4.2 | `ArwPoint.blockS7_holds` | bounds on the noise from the directions of the jumps, `d ≥ 1` |
| Proposition 4.3 (i), compactness | `ArwPoint.blockCompact`* | rescaled jump counts have uniformly convergent subsequences |
| Proposition 4.3 (i), equation | `ArwPoint.blockPde`* | the limit equation, in the sense of distributions only |
| Proposition 4.3 (ii) | `SpreadLine.GrowPiece_holds`* | off the threshold, bounded quadratic odometers are exponentially unlikely, `d ≥ 1`; `ArwPoint.grow_holds` is the case `d ≥ 2` without hypotheses |
| Theorem 4.4 | `SpreadLine.spreadARWAll_holds` | the tail of the odometer and confinement, `d ≥ 1` |
| Lemma 5.1 (i) | `ArwLocalization.AddCone_holds` | adding a particle keeps the cone of measures and the mass. Commutation on measures is not stated as such |
| Lemma 5.1 (ii), projections | `ArwLocalization.ConeFacts_holds` | `0 ≤ Q_i μ ≤ μ`, and the cone is kept. Not all of the other identities are stated |
| Lemma 5.1 (ii), final laws | `ArwLocalization.PoissonCone_holds` | the final law is in the cone, for independent Poisson inputs; the text has deterministic inputs |
| Lemma 5.1 (iii) | `ArwLocalization.Recursion_holds` | the recursion, for measures in the cone and tested against functions; the text says every measure |
| Lemma 5.2, occupation | `ArwLocalization.Loss_holds` | the gain of occupation as a sum along a killed walk |
| Lemma 5.2, jumps | `ArwLocalization.Visits_holds` | the expected number of jumps as such a sum, see [Scope](#scope) |
| Lemma 6.1 | `ArwLocalization.Gain_holds`* | a cube of added particles raises the occupation; boxes `B_N`, `d ≥ 1` |
| Lemma 6.2 | `ArwLocalization.Force_holds`* | every interior box contains a site where weight is lost |
| Proposition 6.3 | `ArwLocalization.Decay_holds`* | stretched exponential decay of the effect of one added particle, `d ≥ 1`, see [Scope](#scope) |
| Section 6, local approximation | `ArwLocalization.Local_holds`* | the second item of the theorem |
| Section 7, variance | `ArwLocalization.Variance_holds` | summable covariances and the limit of the variances, given the local approximation |
| Section 7, Gaussian limit | `ArwLocalization.Clt_holds`* | the central limit theorem, given the local approximation |
| Section 7, positivity | `ArwLocalization.Positive_holds`* | `σ² > 0`, given the local approximation |

## The spread theorems in every dimension

The main theorem of the AI-generated text
[on spread below the critical density](../../results/07-subcritical-behavior/spread.tex) is stated for every `d ≥ 1`. The
folders [`arw-spread`](../arw-spread) and [`sandpile-spread`](../sandpile-spread) state it for `d ≥ 2`. The statements for
every `d ≥ 1` are in [`SpreadLine/Statements.lean`](SpreadLine/Statements.lean), with the definitions of those two folders,
and are proved without hypotheses in [`SpreadLine/Main.lean`](SpreadLine/Main.lean).

| Theorem 1.1 of that text | Lean declaration | Statement over Mathlib only |
| --- | --- | --- |
| activated random walk | `SpreadLine.spreadARWAll_holds` | [`ArwSpreadAllAudit/`](ArwSpreadAllAudit/README.md) |
| stochastic sandpile | `SpreadLine.spreadSandpileAll_holds` | [`SandpileSpreadAllAudit/`](SandpileSpreadAllAudit/README.md) |

The steps of the two spread theorems and of the theorem here are proved in the folders beside this one, with `1 ≤ d` where
dimension one needs them.

## Scope

What the theorem does not cover:

* The central limit theorem is about activated random walk only, as is its text. It says nothing about the stochastic
  sandpile.
* The process in continuous time is not formalized. The statement is about stacks of instructions.
* No values are given for `C`, `c`, `β` or `σ²`, and no rate of convergence in the central limit theorem.

Where a listed result differs from the text in more than a word:

* **Proposition 4.1.** Lean asks for `k ≥ C (m² + log(2m) |Q|)` jumps at every site of a cube `Q` of side `m`; the text
  asks for `k ≥ C₁ m²`. In `d = 1` a cube has `|Q| = m`, so the condition is `k ≥ 2C m²`, as in the text up to the
  constant. Lean bounds the probability by `3 π_Q(E)` plus an error, the text by `π_Q(E)` plus an error. The proofs here
  use the Lean form only.
* **Lemma 5.1.** The identities behind (i) and (ii) are `commuteW`, `stabUnique`, `projComm`, `projTwice` and
  `proj_idem` in `arw-monotonicity`.
* **Lemma 5.2.** In Lean the quantity `H` of the text is *defined* as the supremum of the sum along the walk. Its tie to
  the number of jumps is made by `Balance_holds` and `Derivative_holds`.
* **Lemma 6.1.** The gap in density is `δ = (ρ_c − p)/5`. The states before and after the addition are treated in
  `Before_holds` and `After_holds`.
* **Proposition 6.3.** It is stated for sites with `N ≤ 8 |i_k − x_k|` for some coordinate `k`, and for densities
  `q ≤ p`.

Where the proof differs from the text:

* **Lemma 4.2 (i).** The text gets the decay in time by splitting the semigroup at half the time. For `d ≥ 2` Lean gets it
  from the product form of the killed kernel. In dimension one Lean uses the energy identity of the killed Green function
  instead.
* In the proof of Proposition 6.3 the loss of weight is bounded with `Q_j 1 ≤ 1`. The bound `‖Q_i‖ ≤ 1/s` is not used.
* The identity of the limiting density with `ρ_c`, and `ρ_c > 0`, come from the libraries beside this folder. See
  [`arw-spread`](../arw-spread/README.md).

Relation to the literature:

* The text uses Lemmas 1–4 of L. T. Rolla and V. Sidoravicius, *Invent. Math.* **188** (2012), 127–150
  ([arXiv:0908.1152](https://arxiv.org/abs/0908.1152)).
* It uses Theorem 7.1 of L. T. Rolla, *Probab. Surv.* **17** (2020), 478–544
  ([arXiv:1906.05037](https://arxiv.org/abs/1906.05037)).
* It uses Proposition 9 of L. Levine and V. Silvestri, *Probab. Surv.* **21** (2024)
  ([arXiv:2306.01698](https://arxiv.org/abs/2306.01698)).
* The Lean proof takes nothing from the literature as a hypothesis. What it needs of these facts is proved in this
  repository or in the libraries that it requires.
* T. Johnson and J. Richey, *Electron. Commun. Probab.* **31** (2026), no. 74
  ([arXiv:2510.05514](https://arxiv.org/abs/2510.05514)), prove matching upper and lower stretched exponential tails of
  the odometer in dimension one, for Bernoulli initial particles. The theorem here is for Poisson initial particles.

## Checking the proofs

* The library contains no `sorry`. The theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`;
  `scripts/check_axioms.py` checks this.
* Three theorems are restated using only Mathlib, each in its own folder, with its own `Challenge.lean`,
  `Solution.lean` and `comparator.json`:

  | Theorem | Proved in the library as | Restated as | Folder |
  | --- | --- | --- | --- |
  | the central limit theorem of this folder | `SpreadLine.localizationAll_holds` | `ArwLocalizationAudit.localization_arw` | [`ArwLocalizationAudit/`](ArwLocalizationAudit/README.md) |
  | spread of activated random walk below the critical density | `SpreadLine.spreadARWAll_holds` | `ArwSpreadAllAudit.spread_arw` | [`ArwSpreadAllAudit/`](ArwSpreadAllAudit/README.md) |
  | spread of the stochastic sandpile below the critical density | `SpreadLine.spreadSandpileAll_holds` | `SandpileSpreadAllAudit.subcritical_sandpile` | [`SandpileSpreadAllAudit/`](SandpileSpreadAllAudit/README.md) |

  Each `Challenge.lean` contains one intentional `sorry`, in place of the proof.
* `./scripts/run_comparators.sh` checks with [leanprover/comparator](https://github.com/leanprover/comparator) that the
  library proves these restated theorems. The workflow behind the second badge runs it.
* The workflow behind the first badge builds the library, scans it for forbidden tokens and checks the axioms.
* No person has read the argument, and no person has yet compared the Lean statements with the text or with the
  literature.

## Building

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`. From this folder:

```bash
lake exe cache get
lake build Localization ArwStacks
python3 -I scripts/check_axioms.py
```

The folders `arw-spread`, `sandpile-spread`, `arw-point-source`, `arw-thermodynamic` and `arw-stacks` are path
requirements. They require [`sandpile-point-source`](../sandpile-point-source),
[`critical-densities`](../critical-densities), [`arw-paired-d1`](../arw-paired-d1), [`arw-density`](../arw-density) and
`arw-monotonicity` in the same way. The other dependency is
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at commit
`22677ece398a7f064de9d76424a64e118ff97f79`.

Apart from the intentional `sorry`, the files of this folder and of the other folders named here build without warnings,
except `arw-monotonicity`. That library gives three: an unreferenced variable name in `ArwMonotonicity/Sampling.lean`, a deprecated
lemma name in `ArwMonotonicity/Root.lean`, and an unused simp argument in `ArwMonotonicity/BeforeCone.lean`.

## Repository layout

* `Localization/Statements.lean`: the definitions and the theorem.
* `Localization/Pieces.lean`: the statements of the steps.
* `Localization/Root.lean`: the steps give the theorem.
* `Localization/Main.lean`: the theorem for `d ≥ 2`; `Localization/LineMain.lean`: the theorem for every `d ≥ 1`
  from the spread theorem for every `d ≥ 1`.
* `SpreadLine/`: the three theorems for every `d ≥ 1`. `Statements.lean` states them, `Pieces.lean` the steps,
  `Root.lean` derives the theorems from the steps, and `Main.lean` proves them without hypotheses.
* `ArwLocalizationAudit/`, `ArwSpreadAllAudit/`, `SandpileSpreadAllAudit/`: the theorems restated over Mathlib, for the
  comparator.
* `scripts/`: the checks named above.
* `formalization.yaml`: a description of the project in a standard format.

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude), under the direction of Ahmed
Bou-Rabee. Every proof is checked by the Lean kernel.

## Authors and citation

The Lean code is by Ahmed Bou-Rabee. The text is AI-generated and unverified, as said at the top. To cite the
formalization, give this folder of the repository [ARW-Critical](https://github.com/nitromannitol/ARW-Critical) and the
commit.

## License

Apache 2.0, see [`LICENSE`](LICENSE).
