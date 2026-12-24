# Subcritical activated random walk: density, odometer and confinement, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-spread.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-spread.yml)
[![Comparator audit](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-spread-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-spread-comparator.yml)

A formalization in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee. It formalizes the main theorem of this text **for
activated random walk, in `d ≥ 2`**:

> **AI-generated text, unverified.** *The Poisson fixation threshold, local odometers, and exponential confinement in two
> stochastic sandpiles.* [PDF](../../results/07-subcritical-behavior/spread.pdf),
> [source](../../results/07-subcritical-behavior/spread.tex). Line numbers "l." below and in the Lean files are those of
> `spread.tex` at commit `192a3acc77ab6e3afb47912ee16aa43ab6848156`.

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder. **The text states its theorem for
activated random walk and for the stochastic sandpile, in every `d ≥ 1`. The stochastic sandpile and dimension one are
not in the theorem proved here.**

## The theorem

**The model.** Activated random walk on `ℤ^d`. An active particle jumps to a uniformly chosen nearest neighbour at rate
1. When it is alone on its site, it also falls asleep at rate `λ > 0`. A sleeping particle does not move, and it wakes
when another particle arrives. Here the system is read through stacks of instructions, one independent sequence at each
site: sleep with probability `λ/(1+λ)`, otherwise jump to a uniform neighbour. Continuous time is not formalized.

**The threshold.** Put independent Poisson numbers of particles of mean `r` on the box `{-n, ..., n}^d`, stabilize the
box, with particles removed when they leave it, and count the instructions used at the origin. Call `r` fixating if
these counts are tight in `n`: for every `ε > 0` there is `K` such that for every `n` the probability of at least `K`
instructions is below `ε`. The threshold `ρ_c`, `rhoC` in Lean, is the supremum of the fixating means.

Let `d ≥ 2`, `0 < λ < ∞` and `B_R = {-R, ..., R}^d`. Then `0 < ρ_c ≤ 1`, and:

* **concentration of the stationary density.** For every `δ > 0` there are `c > 0` and `C` such that for every `R ≥ 1`,
  under the stationary law of the driven-dissipative chain on `B_R`, the density of particles differs from `ρ_c` by
  more than `δ` with probability at most `C e^(−c |B_R|)`;
* **tail of the odometer.** Let `u(0)` be the number of jumps from the origin when `ℤ^d` is stabilized from independent
  Poisson numbers of particles of mean `p < ρ_c`. There are `c > 0` and `C` with `P(u(0) ≥ k) ≤ C e^(−c √k)` for every
  `k ≥ 1`, and `u(0)` has finite moments of every order;
* **confinement.** Put the Poisson(`p`) particles, `p < ρ_c`, on `B_R` only, and nothing outside. There are `c > 0`
  and `C` such that for every `R ≥ 1`, with probability at least `1 − C e^(−cR)`, no instruction is used outside
  `B_(2R)`.

## The statement in Lean

`SpreadARW` in [`Spread/Statements.lean`](Spread/Statements.lean), namespace `ArwSpread`;
[`ArwSpread.spreadARW_holds`](Spread/Main.lean) proves it, with no hypothesis.

```lean
def SpreadARW : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 2 ≤ d → 0 < lam →
    0 < rhoC d lam ∧ rhoC d lam ≤ 1 ∧
      Concentration d lam ∧ OdometerTail d lam ∧ OdometerMoments d lam ∧ Confinement d lam
```

with, in the same file,

```lean
noncomputable def jumpsInf (d : ℕ) (ω : Stacks d) (x : Site d) : ℕ∞ :=
  if odometer d ω x = ⊤ then ⊤ else (jumpsOut d ω x (odometer d ω x).toNat : ℕ∞)

def cutInput (d R : ℕ) (ω : Stacks d) : Stacks d :=
  (fun x => if x ∈ box d R then ω.1 x else 0, ω.2)

def Concentration (d : ℕ) (lam : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C c : ℝ, 0 < c ∧ ∀ R : ℕ, 1 ≤ R →
    boxFluct d lam R (rhoC d lam) δ ≤ C * Real.exp (-c * ((box d R).card : ℝ))

def OdometerTail (d : ℕ) (lam : ℝ) : Prop :=
  ∀ p : ℝ≥0, p < rhoC d lam → ∃ C c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
    stackMeasure d lam p {ω | (k : ℕ∞) ≤ jumpsInf d ω 0}
      ≤ ENNReal.ofReal (C * Real.exp (-c * Real.sqrt k))

def OdometerMoments (d : ℕ) (lam : ℝ) : Prop :=
  ∀ p : ℝ≥0, p < rhoC d lam → ∀ n : ℕ,
    ∫⁻ ω, (ENat.toENNReal (jumpsInf d ω 0)) ^ n ∂stackMeasure d lam p < ⊤

def Confinement (d : ℕ) (lam : ℝ) : Prop :=
  ∀ p : ℝ≥0, p < rhoC d lam → ∃ C c : ℝ, 0 < c ∧ ∀ R : ℕ, 1 ≤ R →
    stackMeasure d lam p {ω | ∃ x ∉ box d (2 * R), odometer d (cutInput d R ω) x ≠ 0}
      ≤ ENNReal.ofReal (C * Real.exp (-c * R))
```

`rhoC`, `box`, `odometer`, `jumpsOut`, `stackMeasure` and `boxFluct` are those of [`arw-density`](../arw-density) and
[`arw-monotonicity`](../arw-monotonicity). `boxFluct d lam R m δ` is the probability, under the stationary law on
`B_R`, that the density differs from `m` by more than `δ`. The odometer counts instructions, sleep instructions
included; `jumpsInf` counts the jumps among them.

## What of the text is formalized

**The main theorem**, sentence by sentence.

| Theorem `t:main` (l.60-77) | Lean | What differs |
| --- | --- | --- |
| "Let `d ≥ 1`, and consider either ARW with fixed sleep rate `λ ∈ (0, ∞)` or SSM" (l.61) | `2 ≤ d`, `0 < lam` | activated random walk only, and `d ≥ 2` |
| (i), concentration of the stationary density (l.63-66) | `Concentration` | the stationary law `π_V` is `ArwMonotonicity.wired`, the only stationary law of the driven chain (`ArwDensity.driven_stationary`) |
| (ii), tail of the odometer (l.67-70) | `OdometerTail` | the odometer of `ℤ^d` is a supremum over finite sets of sites, `⊤` where it is infinite |
| "In particular, `u(0)` has finite moments of every order" (l.71) | `OdometerMoments` | |
| (iii), confinement (l.72-75) | `Confinement` | "some particle leaves `B_(2R)`" is read as: some instruction is used outside `B_(2R)` |

The threshold of the text is the supremum of the means at which the odometer of `ℤ^d` is finite almost surely. It agrees
with `rhoC` by `ArwDensity.fixates_iff_odometer_lt_top`, in
[`arw-density`](../arw-density/ArwDensity/StationaryDensity.lean). That `ρ_c > 0` and `ρ_c ≤ 1` is part of `SpreadARW`;
the text cites the positivity and does not put it in the theorem.

**The other numbered statements.** The second column names the Lean theorem, which is in this folder or in one of the
folders beside it. Several of these theorems take other statements as hypotheses; the files `Main.lean` of the libraries
prove those and supply them. The statements of the libraries are not those of the text word for word, and no person has
compared them.

| Text | Lean | What differs |
| --- | --- | --- |
| `l:green_basic` (l.111) | `ArwStacks.GreenBasic_holds` | `d ≥ 2`; the bound on the exit time of the walk in continuous time (`e:surv`) is not stated |
| `l:harm_diff` (l.128) | `ArwStacks.HarmDiff_holds` | cubes of side at least `4 · 2^(j−1)`, the text has side at least 4 |
| `l:walk` (l.140) | `ArwPoint.walkConc_holds` | `d ≥ 2`, deterministic starting numbers; the Poisson case is not stated |
| `l:parity` (l.156) | not proved | only the sandpile uses it |
| `l:signed_tools` (l.195), (i) | `ArwStacks.LeastExists_holds`, `LeastMonotone_holds`, `LeastRestrict_holds`, `ShiftBijection_holds`, `InverseEquation_holds`, `FreshDirections_holds`, `SelectionProb_holds`, `Heredity_holds`, `TerminalLawARW_holds`, `MeanJumps_holds` | stated as the point-source text states them |
| `l:signed_tools` (l.195), (ii) | `ArwStacks.PopStops_holds`, `PopUnique_holds`, `PopLaw_holds`, `PopTail_holds`, `PopCompare_holds` | the same |
| `l:signed_tools` (l.195), (iii) | `ArwStacks.InverseEstimate_holds` | the same |
| `p:thermo` (l.218) | `ArwStacks.FirstARW_proved`, `ArwStacks.ThermoARW_holds`; for cubes also `densityTheorem` of [`arw-thermodynamic`](../arw-thermodynamic) (`densityTheoremAll` there is the same in `d ≥ 1`) | ARW, `d ≥ 2` |
| `p:high` (l.250) | `ArwPoint.highARW_holds` | ARW, `d ≥ 2` |
| `l:dir` (l.280) | `ArwPoint.blockS7_holds` | `d ≥ 2` |
| `p:grow` (l.321), (i) | `ArwPoint.blockCompact`, `ArwPoint.blockPde` | the equation in the distributional sense only; both are used inside the proof of `grow_holds` |
| `p:grow` (l.321), (ii) | `ArwPoint.grow_holds` | ARW |
| `e:tail` (l.356) | `ArwSpread.BoxTail_holds` | ARW, uniform over lattice cubes and their sites |
| `l:pair` (l.369) | `ArwPoint.CapPair_holds` | ARW; the bound of `m(x)` by the retained particles is stated, the middle term with the probability of a visit is not |
| `p:empty` (l.390) | `ArwPoint.emptyPath_holds` | ARW, with `H` a natural number |

**Where the proof differs from the text.** The text identifies the limit of the stationary density with `ρ_c` in its
last section, from `p:grow` and `l:walk`, and cites Rolla for the positivity of `ρ_c`. The Lean proof takes both facts
from the libraries beside this folder: `ArwPoint.rhoEqARW_holds`, which rests on the theorem
`density_conjecture_holds` of [`arw-density`](../arw-density). Part (i) comes from `densityTheorem` of
[`arw-thermodynamic`](../arw-thermodynamic), which is about cubes, carried over to the boxes `B_R`.

## What is not proved here

* Theorem `t:main` for the stochastic sandpile.
* Dimension one.
* Any process in continuous time, and `λ = ∞`.
* No values of `c` and `C`.
* The other two texts of the folder `results/07-subcritical-behavior`, `highdim.tex` and `localization.tex`.
* The probabilities are bounded in outer measure; no measurability is claimed.
* No person has checked the text.

## Literature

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
* The credit for the density conjecture and for the facts used about it is given in the README of
  [`arw-density`](../arw-density#credit).

## Where to read

* `Spread/Statements.lean`: the definitions and the statement.
* `Spread/Main.lean`: the theorem, assembled from the parts of the proof.
* `Spread/Root.lean`: how the parts give the theorem.
* [`arw-point-source`](../arw-point-source): the high jump counts, the limit equation and the empty regions.
* [`ArwSpreadAudit/`](ArwSpreadAudit/README.md): the theorem restated using only Mathlib.
  `./scripts/run_comparators.sh` checks with [leanprover/comparator](https://github.com/leanprover/comparator) that the
  library proves it.

The theorem has no hypotheses beyond `d ≥ 2` and `λ > 0`. It uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Libraries used

[`arw-point-source`](../arw-point-source), [`arw-thermodynamic`](../arw-thermodynamic) and
[`arw-stacks`](../arw-stacks), the folders beside this one, as path requirements; they require
[`arw-density`](../arw-density), which requires [`arw-monotonicity`](../arw-monotonicity), in the same way. Mathlib at
`065356127b1d`, and [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at commit
`22677ece398a7f064de9d76424a64e118ff97f79`.

## How this was made

The Lean code of this library was written with AI assistance, using models from Anthropic (Claude).
No person has read the argument, and no person has yet compared the Lean statements with the literature.

## Build

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`.

From this folder:

```bash
lake exe cache get
lake build Spread ArwStacks
python3 -I scripts/check_axioms.py
```

Apart from the intentional `sorry` of `ArwSpreadAudit/Challenge.lean`, the files of this folder, of `arw-point-source`,
of `arw-stacks` and of `arw-thermodynamic` build without warnings. The other libraries give three warnings, which are
not changed here: in `ArwMonotonicity/Sampling.lean` an unreferenced variable name, in `ArwMonotonicity/Root.lean` a
deprecated lemma name, and in `ArwMonotonicity/BeforeCone.lean` an unused simp argument.

## Licence

Apache 2.0, see `LICENSE`.
