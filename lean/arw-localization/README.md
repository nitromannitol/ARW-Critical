# The subcritical odometer of activated random walk: local approximation and central limit theorem, in Lean 4

[![CI](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-localization.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-localization.yml)
[![Comparator](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-localization-comparator.yml/badge.svg)](https://github.com/nitromannitol/ARW-Critical/actions/workflows/arw-localization-comparator.yml)

A formalization in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee. It formalizes the main theorem of this text
**in `d ≥ 2`**:

> **AI-generated text, unverified.** *A subcritical odometer central limit theorem for activated random walk.*
> [PDF](../../results/07-subcritical-behavior/localization.pdf),
> [source](../../results/07-subcritical-behavior/localization.tex). Produced with AI agents run by A. Bou-Rabee.
> Version of 13 December 2026. Line numbers "l." below and in the Lean files are
> those of `localization.tex` at commit `192a3acc77ab6e3afb47912ee16aa43ab6848156`.

AI models wrote the text, and no person has verified its proofs. AI agents directed by Ahmed Bou-Rabee wrote the Lean
statements and proofs, and the Lean kernel checks every proof in this folder. **The text states its theorem for every
`d ≥ 1`; the Lean theorem is for `d ≥ 2` and for activated random walk. Dimension `d = 1` and the stochastic sandpile
are not covered** (the text is about activated random walk only).

## The theorem

In activated random walk on `ℤ^d` an active particle jumps to a uniformly chosen neighbor at rate 1, falls asleep at
rate `λ` when it is alone, and wakes when another particle arrives. Lean works with stacks of instructions: each
instruction is a sleep with probability `λ/(1+λ)` and otherwise a jump to a uniformly chosen neighbor. The process in
continuous time is not formalized.

Start with independent Poisson numbers of particles of mean `p` and stabilize. Let `u(x)` be the number of jumps from
`x`, and `u_B(x)` the number of jumps from `x` when only the finite set `B` is stabilized and particles are removed when
they leave it. The fixation threshold is `ρ_c`.

For `d ≥ 2`, `λ > 0` and `0 < p < ρ_c`, with `B_R(x)` the box of radius `R` around `x`:

* `u(x)` is finite and has a second moment;
* `‖u(x) − u_{B_R(x)}(x)‖₂ ≤ C exp(−c R^β)` for every `x` and every `R ≥ 1`;
* the series `σ² = Σ_z Cov(u(0), u(z))` converges absolutely and `0 < σ² < ∞`;
* `Var(Σ_{x ∈ B_R} u(x)) / |B_R|` tends to `σ²`;
* `|B_R|^(−1/2) Σ_{x ∈ B_R} (u(x) − E u(x))` converges in law to the centered Gaussian of variance `σ²`.

The exponent `β > 0` depends only on `d`; `C` and `c > 0` depend on `d`, `λ` and `p`. No values are given.

The threshold `ρ_c`, `rhoC` in Lean, is defined from finite boxes. Put independent Poisson numbers of particles of mean
`r` on the box `{-n, ..., n}^d`, stabilize the box, with particles removed when they leave it, and count the
instructions used at the origin. Call `r` fixating if these counts are tight in `n`: for every `ε > 0` there is `K` such
that for every `n` the probability of at least `K` instructions is below `ε`. Then `ρ_c` is the supremum of the fixating
means. That `0 < ρ_c`, so that there are densities `p` below it, is part of `ArwSpread.spreadARW_holds`.

The text takes `ρ_c` to be the supremum of the means at which `u(0)` is finite almost surely. The two agree:
`ArwDensity.fixates_iff_odometer_lt_top`, in
[`arw-density`](../arw-density/ArwDensity/StationaryDensity.lean), says that `r` is fixating exactly when the number of
instructions used at the origin of `ℤ^d` is almost surely finite, and `u(0)` is defined in Lean to be infinite exactly
when that number is.

## The statement in Lean

From [`Localization/Statements.lean`](Localization/Statements.lean):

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

/-- The conclusions of the theorem at one density, with exponent `β`. -/
structure Conclusions (d : ℕ) (lam : ℝ) (p : ℝ≥0) (β : ℝ) : Prop where
  /-- `u(x)` is finite. -/
  finite : ∀ᵐ ω ∂stackMeasure d lam p, ∀ x, ArwSpread.jumpsInf d ω x ≠ ⊤
  /-- `u(x)` is square integrable. -/
  memLp : ∀ x, MemLp (fun ω => uInf d ω x) 2 (stackMeasure d lam p)
  /-- `e:local`, l.68-70. -/
  local_approx : ∃ C c : ℝ, 0 < c ∧ ∀ (x : Site d) (R : ℕ), 1 ≤ R →
    eLpNorm (fun ω => uInf d ω x - uBox d R ω x) 2 (stackMeasure d lam p)
      ≤ ENNReal.ofReal (C * Real.exp (-c * (R : ℝ) ^ β))
  /-- l.71-78: the variance series, the normalized variances and the Gaussian limit. -/
  clt : ∃ σ2 : ℝ≥0, 0 < σ2 ∧
    Summable (fun z : Site d =>
      |cov[fun ω => uInf d ω 0, fun ω => uInf d ω z; stackMeasure d lam p]|) ∧
    (σ2 : ℝ) = ∑' z : Site d,
      cov[fun ω => uInf d ω 0, fun ω => uInf d ω z; stackMeasure d lam p] ∧
    Filter.Tendsto (fun R : ℕ =>
        variance (fun ω => ∑ x ∈ box d R, uInf d ω x) (stackMeasure d lam p)
          / ((box d R).card : ℝ)) Filter.atTop (𝓝 (σ2 : ℝ)) ∧
    ∀ f : ℝ →ᵇ ℝ, Filter.Tendsto
      (fun R : ℕ => ∫ ω, f (normSum d lam p R ω) ∂stackMeasure d lam p) Filter.atTop
      (𝓝 (∫ y, f y ∂gaussianReal 0 σ2))

/-- **Theorem `t:main`** of `localization.tex` for activated random walk, `d ≥ 2`. -/
def LocalizationARW : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ β : ℝ, 0 < β ∧
    ∀ (lam : ℝ), 0 < lam → ∀ p : ℝ≥0, 0 < p → p < rhoC d lam → Conclusions d lam p β
```

The proof is `theorem localizationARW_holds : LocalizationARW` in [`Localization/Main.lean`](Localization/Main.lean).
`stackMeasure d lam p` is the law of the Poisson numbers together with the independent stacks, `box d R` is
`{-R, ..., R}^d`, `ArwSpread.jumpsV d V` counts the jumps in the stabilization of `V`, and `ArwSpread.jumpsInf` is its
value on all of `ℤ^d`.

## What of the text is formalized

**The main theorem**, sentence by sentence.

| Theorem `t:main`, Theorem 1.1 (l.66-79) | Lean | What differs |
| --- | --- | --- |
| "Let `d ≥ 1` be an integer, let `λ ∈ (0, ∞)`, and let `0 < p < ρ_c`" (l.67) | `2 ≤ d`, `0 < lam`, `0 < p`, `p < rhoC d lam` | `d ≥ 2`; `ρ_c` as above |
| "there exist `C(p, λ, d)`, `c(p, λ, d) > 0` and `β(d) > 0` such that, for every `x` and every `R ≥ 1`", `e:local` (l.67-70) | `Conclusions.local_approx` | |
| "the series `σ²` converges absolutely and satisfies `0 < σ² < ∞`" (l.71) | the first three parts of `Conclusions.clt` | |
| "the normalized variances satisfy" (l.71-74) | the fourth part of `Conclusions.clt` | |
| the convergence in law to `N(0, σ²)` (l.75-78) | the fifth part of `Conclusions.clt` | tested on bounded continuous functions |

That `u(x)` is finite and square integrable, which the text takes from the tail of the odometer, is stated in Lean as
`Conclusions.finite` and `Conclusions.memLp`.

**The other numbered statements.** The second column names the Lean theorem, which is in this folder or in one of the
folders beside it. Several of these theorems take other statements as hypotheses; the files `Main.lean` of the libraries
prove those and supply them. The statements of the libraries are not those of the text word for word, and no person has
compared them.

| Text | Lean | What differs |
| --- | --- | --- |
| `l:green_basic` (l.115) | `ArwStacks.GreenBasic_holds` | `d ≥ 2`; the bound on the exit time of the walk in continuous time (`e:surv`) and the formula in dimension one are not stated |
| `l:harm_diff` (l.144) | `ArwStacks.HarmDiff_holds` | cubes of side at least `4 · 2^(j−1)`, the text has side at least 4 |
| `l:walk` (l.156) | `ArwPoint.walkConc_holds` | `d ≥ 2`, deterministic starting numbers, with `log(2m)` for `g_m`; the Poisson case is not stated |
| `l:map` (l.198) | `ArwStacks.LeastExists_holds`, `LeastMonotone_holds`, `LeastRestrict_holds`, `ShiftBijection_holds`, `InverseEquation_holds`, `FreshDirections_holds`, `SelectionProb_holds`, `Heredity_holds`, `TerminalLawARW_holds` | stated in the parts that the proofs use |
| `l:mean` (l.212) | `ArwStacks.MeanJumps_holds` | |
| `l:pop` (l.220) | `ArwStacks.PopStops_holds`, `PopUnique_holds`, `PopLaw_holds`, `PopTail_holds`, `PopCompare_holds` | stated in the parts that the proofs use |
| `l:inverse` (l.234) | `ArwStacks.InverseEstimate_holds` | stated for a symmetric walk on a finite network |
| `p:test` (l.257) | `ArwStacks.TestARW_holds` | |
| `l:net` (l.284) | `ArwStacks.PotentialNet_holds` | |
| `l:quad_scale` (l.292) | `ArwStacks.GoodScale_holds` | |
| `t:thermo` (l.302) | `densityTheorem` of [`arw-thermodynamic`](../arw-thermodynamic), built on `ArwStacks.FirstARW_proved` and `ArwStacks.ThermoARW_holds` | used here in `d ≥ 2`; that folder also has it in `d = 1` (`densityTheoremAll`); the density is `ρ_c`, which the text identifies later |
| `p:high` (l.340) | `ArwPoint.highARW_holds` | **weaker than the text**: it asks `k ≥ C (m² + log(2m) |Q|)`, the text `k ≥ C₁ m²`, and it bounds by `3 π_Q(E)` plus the error, the text by `π_Q(E)` plus the error. The proofs here use the Lean form only |
| `l:dir_bounds` (l.364) | `ArwPoint.blockS7_holds` | `d ≥ 2` |
| `p:grow` (l.397), (i) | `ArwPoint.blockCompact`, `ArwPoint.blockPde` | the equation in the distributional sense only; both are used inside the proof of `grow_holds` |
| `p:grow` (l.397), (ii) | `ArwPoint.grow_holds` | |
| `t:spread` (l.419) | `ArwSpread.spreadARW_holds` | `d ≥ 2`; see [`arw-spread`](../arw-spread) |
| `l:cone_alg` (l.460), (i) | `commuteW` and `stabUnique` of [`arw-monotonicity`](../arw-monotonicity); `ArwLocalization.AddCone_holds` | the addition operators keep the cone and the mass; their commutation on measures is not stated as such here |
| `l:cone_alg` (l.460), (ii) | `ArwLocalization.ConeFacts_holds`, `PoissonCone_holds`; `projComm`, `projTwice`, `proj_idem` of `arw-monotonicity` | `0 ≤ Q_i μ ≤ μ` and the cone is kept. For terminal laws the text starts from deterministic inputs, `PoissonCone_holds` from independent Poisson inputs. Not all of the other identities of (ii) are stated here |
| `l:cone_alg` (l.460), (iii) | `ArwLocalization.Recursion_holds` | for measures in the cone and tested against functions; the text says every measure |
| `l:walk_rep` (l.506) | `ArwLocalization.Loss_holds`, `Visits_holds`, with `Balance_holds` and `Derivative_holds` | in Lean the quantity `H` (`hJumps`) is *defined* as the supremum of the walk sum, the right side of `e:visits`; its tie to the number of jumps is made by the mass balance `Balance_holds` and by `Derivative_holds` |
| `l:gain` (l.543) | `ArwLocalization.Before_holds`, `After_holds`, `Gain_holds` | `d ≥ 2`, boxes `B_N`, `δ = (ρ_c − p)/5` |
| `l:force` (l.568) | `ArwLocalization.Force_holds` | |
| `p:decay` (l.597) | `ArwLocalization.Decay_holds` | `d ≥ 2`; for sites with `N ≤ 8 |i_k − x_k|` for some coordinate `k`, and densities `q ≤ p` |

The three displays of the proof of the theorem are `ArwLocalization.Local_holds` (`e:local`, l.636-661),
`Variance_holds`, `Clt_holds` and `Positive_holds` (l.663-705).

**Where the proof differs from the text.** In the proof of `p:decay` the loss of weight is bounded with `Q_j 1 ≤ 1`, so
the bound `‖Q_i‖ ≤ 1/s` is not used. The identity of the limiting density with `ρ_c` and the positivity of `ρ_c` come
from the libraries beside this folder, as described in [`arw-spread`](../arw-spread/README.md).

## What this library takes from the folders beside it

Two theorems of the same repository are used as proved theorems, not as hypotheses:

* `ArwThermodynamic.densityTheorem` of [`arw-thermodynamic`](../arw-thermodynamic): the density of the driven chain on
  cubes concentrates at `ρ_c`, exponentially in the volume;
* `ArwSpread.spreadARW_holds` of [`arw-spread`](../arw-spread): the main theorem of
  [`spread.tex`](../../results/07-subcritical-behavior/spread.tex), for activated random walk in `d ≥ 2`.

## What is not proved here

* Dimension `d = 1`, which the text includes.
* The stochastic sandpile. The text does not treat it, and nothing here is about it.
* Activated random walk in continuous time.
* Any value or rate for `C`, `c`, `β` or `σ²`, beyond what is stated above.
* Any rate of convergence in the central limit theorem.

## Literature

The text uses Lemmas 1–4 of L. T. Rolla and V. Sidoravicius, *Invent. Math.* **188** (2012), 127–150
([arXiv:0908.1152](https://arxiv.org/abs/0908.1152)); Theorem 7.1 of L. T. Rolla, *Probab. Surv.* **17** (2020),
478–544 ([arXiv:1906.05037](https://arxiv.org/abs/1906.05037)); and Proposition 9 of L. Levine and V. Silvestri,
*Probab. Surv.* **21** (2024) ([arXiv:2306.01698](https://arxiv.org/abs/2306.01698)). The Lean proof takes nothing from
the literature as a hypothesis; what it needs of these facts is proved in this repository or in the libraries that it
requires.

T. Johnson and J. Richey, *Electron. Commun. Probab.* **31** (2026), no. 74
([arXiv:2510.05514](https://arxiv.org/abs/2510.05514)), prove matching upper and lower stretched-exponential tails of the
odometer in dimension one, for Bernoulli initial particles. That is a different dimension from the theorem here.

## Where to read

* `Localization/Statements.lean`: the definitions and the statement.
* `Localization/Main.lean`: the theorem, assembled from the parts of the proof.
* `Localization/Root.lean`: how the parts give the theorem.
* [`arw-spread`](../arw-spread): the tail of the odometer and confinement.
* [`ArwLocalizationAudit/`](ArwLocalizationAudit/README.md): the theorem restated using only Mathlib.
  `./scripts/run_comparators.sh` checks with [leanprover/comparator](https://github.com/leanprover/comparator) that the
  library proves it.

The theorem has no hypotheses beyond `d ≥ 2`, `λ > 0` and `0 < p < ρ_c`. It uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

## Libraries used

[`arw-spread`](../arw-spread), [`arw-point-source`](../arw-point-source),
[`arw-thermodynamic`](../arw-thermodynamic) and [`arw-stacks`](../arw-stacks), the folders beside this one, as path
requirements; they require [`arw-density`](../arw-density), which requires [`arw-monotonicity`](../arw-monotonicity), in
the same way. Mathlib at `065356127b1d`, and
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at commit
`22677ece398a7f064de9d76424a64e118ff97f79`.

## How this was made

The Lean code of this library was written with AI assistance, using models from Anthropic (Claude).
No person has read the argument, and no person has yet compared the Lean statements with the text or with the literature.

## Build

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`.

From this folder:

```bash
lake exe cache get
lake build Localization ArwStacks
python3 -I scripts/check_axioms.py
```

Apart from the intentional `sorry` of `ArwLocalizationAudit/Challenge.lean`, the files of this folder, of `arw-spread`,
of `arw-point-source`, of `arw-stacks` and of `arw-thermodynamic` build without warnings. The other libraries give three
warnings, which are not changed here: in `ArwMonotonicity/Sampling.lean` an unreferenced variable name, in
`ArwMonotonicity/Root.lean` a deprecated lemma name, and in `ArwMonotonicity/BeforeCone.lean` an unused simp argument.

## Licence

Apache 2.0, see `LICENSE`.
