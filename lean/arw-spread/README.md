# Subcritical activated random walk: density, odometer and confinement, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-spread.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-spread.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-spread-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-spread-comparator.yml)

A Lean 4 formalization, with Mathlib, of the main theorem of this text **for activated random walk, in dimension
`d ≥ 2`**:

> **AI-generated text, unverified.** *The Poisson fixation threshold, local odometers, and exponential confinement in two
> stochastic sandpiles.* Produced with AI agents run by A. Bou-Rabee. Version of 13 December 2026.
> [PDF](../../results/07-subcritical-behavior/spread.pdf) ·
> [source](../../results/07-subcritical-behavior/spread.tex)

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder.

Activated random walk is a system of particles on `ℤ^d` that jump at random, fall asleep when alone, and wake each
other. Below a critical density `ρ_c` the activity at every site dies out. The theorem says how strongly: the number of
jumps from a site has a stretched exponential tail, and particles started in a box rarely get far out of it. It also
says that a box driven by added particles settles at the same density `ρ_c`. Nothing is assumed beyond `d ≥ 2` and a
positive sleep rate.

The text states its theorem for activated random walk and for the stochastic sandpile, in every `d ≥ 1`. **The
stochastic sandpile and dimension one are not in the theorem proved here.** The theorem for the stochastic sandpile and
`d ≥ 2` is proved in [`sandpile-spread`](../sandpile-spread), and both theorems for every `d ≥ 1` in
[`arw-localization`](../arw-localization).

## The theorem

**The model.** An active particle on `ℤ^d` jumps to a uniformly chosen nearest neighbor at rate 1. When it is alone on
its site, it also falls asleep at rate `λ > 0`. A sleeping particle does not move, and it wakes when another particle
arrives.

**Stacks of instructions.** Lean uses an equivalent description without a clock. Every site carries an independent
sequence of instructions. Each instruction is a sleep with probability `λ/(1+λ)`, and otherwise a jump to a uniformly
chosen neighbor. A site with an active particle uses its next instruction. To *stabilize* a set of sites is to use
instructions there until no active particle is left in it.

**The threshold.** Put independent Poisson numbers of active particles of mean `r` on the box `{-n, ..., n}^d`.
Stabilize the box, with particles removed when they leave it, and count the instructions used at the origin. Call `r`
*fixating* if these counts are tight in `n`: for every `ε > 0` there is `K` such that for every `n` the probability of
at least `K` instructions is below `ε`. The threshold `ρ_c` is the supremum of the fixating means.

**The driven chain.** Fix a finite set of sites. Add an active particle at a uniformly chosen site, stabilize the set,
with particles removed when they leave it, and repeat. This is a Markov chain on configurations of sleeping particles,
and it has exactly one stationary law.

Let `d ≥ 2`, `λ > 0` and `B_R = {-R, ..., R}^d`. Then `0 < ρ_c ≤ 1`, and:

* **Concentration of the stationary density.** For every `δ > 0` there are `c > 0` and `C` such that the following holds
  for every `R ≥ 1`. Under the stationary law on `B_R`, the density of particles differs from `ρ_c` by more than `δ`
  with probability at most `C exp(−c |B_R|)`.
* **Tail of the odometer.** Let `u(0)` be the number of jumps from the origin when `ℤ^d` is stabilized from independent
  Poisson numbers of mean `p < ρ_c`. There are `c > 0` and `C` with `P(u(0) ≥ k) ≤ C exp(−c √k)` for every `k ≥ 1`.
  In particular `u(0)` has finite moments of every order.
* **Confinement.** Let `p < ρ_c`, and put the Poisson particles of mean `p` on `B_R` only. There are `c > 0` and `C`
  such that for every `R ≥ 1`, with probability at least `1 − C exp(−cR)`, no instruction is used outside `B_{2R}`.

## The main theorems in Lean

The statement is `SpreadARW` in [`Spread/Statements.lean`](Spread/Statements.lean), in the namespace `ArwSpread`. The
proof is `spreadARW_holds` in [`Spread/Main.lean`](Spread/Main.lean).

| Theorem 1.1 of the text | Part of `SpreadARW` | How Lean says it |
| --- | --- | --- |
| (i) concentration of the stationary density | `Concentration` | the stationary law is `ArwMonotonicity.wired`; by `ArwDensity.driven_stationary` it is the only one of the driven chain |
| (ii) tail of the odometer | `OdometerTail` | the odometer of `ℤ^d` is a supremum over finite sets of sites, and `⊤` where it is infinite |
| (ii) moments of the odometer | `OdometerMoments` | every natural power has a finite integral |
| (iii) confinement | `Confinement` | "some particle leaves `B_{2R}`" is read as: some instruction is used outside `B_{2R}` |

```lean
def SpreadARW : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 2 ≤ d → 0 < lam →
    0 < rhoC d lam ∧ rhoC d lam ≤ 1 ∧
      Concentration d lam ∧ OdometerTail d lam ∧ OdometerMoments d lam ∧ Confinement d lam
```

with, in the same file,

```lean
def Concentration (d : ℕ) (lam : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C c : ℝ, 0 < c ∧ ∀ R : ℕ, 1 ≤ R →
    boxFluct d lam R (rhoC d lam) δ ≤ C * Real.exp (-c * ((box d R).card : ℝ))
```

```lean
def OdometerTail (d : ℕ) (lam : ℝ) : Prop :=
  ∀ p : ℝ≥0, p < rhoC d lam → ∃ C c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
    stackMeasure d lam p {ω | (k : ℕ∞) ≤ jumpsInf d ω 0}
      ≤ ENNReal.ofReal (C * Real.exp (-c * Real.sqrt k))
```

```lean
def OdometerMoments (d : ℕ) (lam : ℝ) : Prop :=
  ∀ p : ℝ≥0, p < rhoC d lam → ∀ n : ℕ,
    ∫⁻ ω, (ENat.toENNReal (jumpsInf d ω 0)) ^ n ∂stackMeasure d lam p < ⊤
```

```lean
def Confinement (d : ℕ) (lam : ℝ) : Prop :=
  ∀ p : ℝ≥0, p < rhoC d lam → ∃ C c : ℝ, 0 < c ∧ ∀ R : ℕ, 1 ≤ R →
    stackMeasure d lam p {ω | ∃ x ∉ box d (2 * R), odometer d (cutInput d R ω) x ≠ 0}
      ≤ ENNReal.ofReal (C * Real.exp (-c * R))
```

How to read the statement:

* `rhoC` is `ρ_c`, and `box d R` is `B_R`.
* `stackMeasure d lam p` is the joint law of the Poisson numbers of mean `p` and the independent stacks.
* `boxFluct d lam R m δ` is the probability, under the stationary law on `B_R`, that the density differs from `m` by
  more than `δ`.
* `odometer` counts all instructions used at a site when `ℤ^d` is stabilized, sleep instructions included. `jumpsInf`
  counts the jumps among them.
* `cutInput d R` removes the particles outside `B_R` and keeps the stacks.

The text defines `ρ_c` as the supremum of the means at which the odometer of `ℤ^d` is finite almost surely. The two
definitions agree, by `ArwDensity.fixates_iff_odometer_lt_top` in
[`arw-density`](../arw-density/ArwDensity/StationaryDensity.lean). The bounds `0 < ρ_c ≤ 1` are part of `SpreadARW`; the
text cites the positivity and does not put it in the theorem.

## All numbered results

The numbers are those of the PDF. Names beginning with `ArwSpread` are in this folder. The others are in
[`arw-point-source`](../arw-point-source) (`ArwPoint`), [`arw-stacks`](../arw-stacks) and
[`arw-thermodynamic`](../arw-thermodynamic).

The Lean statements are not word for word those of the text, and no person has compared them. All of them are for
activated random walk only. The column "Content" says where else they are known to differ. An asterisk marks a theorem
that takes other statements as hypotheses. All of these are proved, and the files `Main.lean` supply them.

| Text | Lean declaration | Content |
| --- | --- | --- |
| Theorem 1.1 | `ArwSpread.spreadARW_holds` | the main theorem, `d ≥ 2` |
| Lemma 2.1 | `ArwStacks.GreenBasic_holds` | bounds on the Green function of a finite set; `d ≥ 2`. The bound on the exit time in continuous time is not stated |
| Lemma 2.2 | `ArwStacks.HarmDiff_holds` | differences of order `j` of discrete harmonic functions, on cubes of side at least `4 · 2^(j−1)`; the text has side at least 4 |
| Lemma 2.3 | `ArwPoint.walkConc_holds` | concentration of visit counts of independent walks; `d ≥ 1`, deterministic starting numbers. The Poisson case is not stated |
| Lemma 2.4 | not proved here | only the stochastic sandpile uses it; see [`sandpile-spread`](../sandpile-spread) |
| Lemma 3.1 (i), existence | `ArwStacks.LeastExists_holds` | the equation for the jump counts has a least solution |
| Lemma 3.1 (i), monotonicity | `ArwStacks.LeastMonotone_holds` | the least solution increases with the source |
| Lemma 3.1 (i), restriction | `ArwStacks.LeastRestrict_holds` | the least solution on a subset |
| Lemma 3.1 (i), bijection | `ArwStacks.ShiftBijection_holds`* | shifting the stacks by the solution carries one conditioned law to the other |
| Lemma 3.1 (i), inverse | `ArwStacks.InverseEquation_holds` | the negative of the jump counts solves the equation for the shifted stacks |
| Lemma 3.1 (i), freshness | `ArwStacks.FreshDirections_holds`* | the unused instructions stay independent and fresh |
| Lemma 3.1 (i), normalization | `ArwStacks.SelectionProb_holds` | the conditioning event has probability `det(I − P)`, which is positive |
| Lemma 3.1 (i), subsets | `ArwStacks.Heredity_holds` | the second conditioning event passes to subsets |
| Lemma 3.1 (i), terminal law | `ArwStacks.TerminalLawARW_holds` | the final configuration has the law reached from one particle per site |
| Lemma 3.1 (i), mean | `ArwStacks.MeanJumps_holds` | the mean of the jump counts in terms of the Green function |
| Lemma 3.1 (ii), termination | `ArwStacks.PopStops_holds` | removal of cycles stops almost surely |
| Lemma 3.1 (ii), uniqueness | `ArwStacks.PopUnique_holds` | its result does not depend on the order |
| Lemma 3.1 (ii), law | `ArwStacks.PopLaw_holds` | the remaining stacks have the conditioned law and are independent of the numbers removed |
| Lemma 3.1 (ii), tail | `ArwStacks.PopTail_holds` | the law of the number removed at one site |
| Lemma 3.1 (ii), comparison | `ArwStacks.PopCompare_holds` | the solutions before and after the removal |
| Lemma 3.1 (iii) | `ArwStacks.InverseEstimate_holds` | the solution is close to its mean given the final configuration |
| Proposition 3.2, a first sequence | `ArwStacks.FirstARW_proved` | along some sequence of cubes the potential of the centered configuration is small; `d ≥ 2` |
| Proposition 3.2, all cubes | `ArwStacks.ThermoARW_holds` | from such a sequence, concentration of the density on every large cube; `d ≥ 2` |
| Proposition 3.2, on cubes | `ArwThermodynamic.densityTheorem` | the two together, with the limit identified as `ρ_c`; `d ≥ 2` |
| Proposition 4.1 | `ArwPoint.highARW_holds` | high jump counts on a cube, `d ≥ 1` |
| Lemma 4.2 | `ArwPoint.blockS7_holds` | bounds on the noise from the directions of the jumps, `d ≥ 1` |
| Proposition 4.3 (i), compactness | `ArwPoint.blockCompact`* | rescaled jump counts have uniformly convergent subsequences |
| Proposition 4.3 (i), equation | `ArwPoint.blockPde`* | the limit equation, in the sense of distributions only |
| Proposition 4.3 (ii) | `ArwPoint.grow_holds` | off the threshold, bounded quadratic odometers are exponentially unlikely, `d ≥ 2` |
| Lemma 5.1 | `ArwPoint.CapPair_holds`* | the pair estimate; the middle term of the text, with the probability of a visit, is not stated |
| Proposition 5.2 | `ArwPoint.emptyPath_holds` | long paths through an empty region are unlikely; `d ≥ 2`, the height `H` is a natural number |
| Section 5, tail of the odometer | `ArwSpread.BoxTail_holds`* | the tail in finite volume, uniform over lattice cubes and their sites |

## Scope

What the theorem does not cover:

* The main theorem of the text for the stochastic sandpile. For `d ≥ 2` it is proved in
  [`sandpile-spread`](../sandpile-spread).
* Dimension one. The theorem for every `d ≥ 1` is `SpreadLine.spreadARWAll_holds` in
  [`arw-localization`](../arw-localization), which builds on this folder.
* Any process in continuous time, and `λ = ∞`. The statement is about stacks of instructions.
* The values of `c` and `C`.
* Measurability. The probabilities are bounded in outer measure, and no measurability is claimed.
* The text `highdim.tex` in the same folder of results. The text `localization.tex` there is treated in
  [`arw-localization`](../arw-localization).

Where the proof differs from the text:

* The text identifies the limit of the stationary density with `ρ_c` in its last section, from Proposition 4.3 and Lemma
  2.3. It cites Rolla for the positivity of `ρ_c`.
* The Lean proof takes both facts from `ArwPoint.rhoEqARW_holds`. That theorem rests on `density_conjecture_holds` of
  [`arw-density`](../arw-density).
* Part (i) comes from `densityTheorem` of `arw-thermodynamic`, which is about cubes, carried over to the boxes `B_R`.

Relation to the literature:

* L. T. Rolla and V. Sidoravicius, *Absorbing-state phase transition for driven-dissipative stochastic dynamics on ℤ*,
  Invent. Math. 188 (2012), 127-150, [arXiv:0908.1152](https://arxiv.org/abs/0908.1152): the representation by stacks
  of instructions.
* L. T. Rolla, *Activated random walks on ℤ^d*, Probab. Surv. 17 (2020), 478-544,
  [arXiv:1906.05037](https://arxiv.org/abs/1906.05037): the text cites it for `ρ_c > 0`.
* L. Levine and V. Silvestri, *Universality conjectures for activated random walk*, Probab. Surv. 21 (2024), 1-27,
  [arXiv:2306.01698](https://arxiv.org/abs/2306.01698). The text relates part (i) to their Conjectures 10 and 11. No
  person has compared the Lean statements with those conjectures.
* T. Johnson and J. Richey, *The odometer in subcritical activated random walk*,
  [arXiv:2510.05514](https://arxiv.org/abs/2510.05514): the stretched exponential tail of the odometer in dimension one.
* C. Hoffman, T. Johnson and M. Junge, *The density conjecture for activated random walk*,
  [arXiv:2406.01731](https://arxiv.org/abs/2406.01731): dimension one.
* Y. Shmalo, *The density and hockey-stick limits for activated random walk on lattice cubes*,
  [10.5281/zenodo.25144440](https://doi.org/10.5281/zenodo.25144440), December 2026. Concurrent work on the density
  limit in `d ≥ 2`. We have not checked that paper.
* The credit for the density conjecture and for the facts used about it is in the
  [README of `arw-density`](../arw-density/README.md).

## Checking the proofs

* The library contains no `sorry`. The theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`;
  `scripts/check_axioms.py` checks this.
* [`ArwSpreadAudit/`](ArwSpreadAudit/README.md) restates the theorem using only Mathlib. Its file `Challenge.lean`
  contains one intentional `sorry`, in place of the proof.
* `./scripts/run_comparators.sh` checks with [leanprover/comparator](https://github.com/leanprover/comparator) that the
  library proves this restated theorem. The workflow behind the second badge runs it.
* The workflow behind the first badge builds the library, scans it for forbidden tokens and checks the axioms.
* No person has read the argument, and no person has yet compared the Lean statements with the literature.

## Building

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`. From this folder:

```bash
lake exe cache get
lake build Spread ArwStacks
python3 -I scripts/check_axioms.py
```

The folders `arw-point-source`, `arw-thermodynamic` and `arw-stacks` are path requirements. They require `arw-density`,
which requires [`arw-monotonicity`](../arw-monotonicity), in the same way. The other dependency is
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at commit
`22677ece398a7f064de9d76424a64e118ff97f79`.

Apart from the intentional `sorry`, the files of this folder and of these three folders build without warnings. The
library `arw-monotonicity` gives three: an unreferenced variable name in `ArwMonotonicity/Sampling.lean`, a deprecated
lemma name in `ArwMonotonicity/Root.lean`, and an unused simp argument in `ArwMonotonicity/BeforeCone.lean`.

## Repository layout

* `Spread/Statements.lean`: the definitions and the theorem.
* `Spread/Pieces.lean`: the statements of the steps.
* `Spread/Root.lean`: the steps give the theorem.
* `Spread/Main.lean`: the theorem without hypotheses.
* `ArwSpreadAudit/`: the theorem restated over Mathlib, for the comparator.
* `scripts/`: the checks named above.

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude), under the direction of Ahmed
Bou-Rabee. Every proof is checked by the Lean kernel.

## Authors and citation

The Lean code is by Ahmed Bou-Rabee. The text is AI-generated and unverified, as said at the top. To cite the
formalization, give this folder of the repository [ARW-Critical](https://github.com/nitromannitol/ARW-Critical) and the
commit.

## License

Apache 2.0, see [`LICENSE`](LICENSE).
