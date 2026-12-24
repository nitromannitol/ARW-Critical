/-
Subcritical activated random walk: concentration of the stationary density, the tail of the
odometer and confinement into an empty exterior.

Definitions and statements as `def ... : Prop`; `ArwSpread.spreadARW_holds` of `Spread/Main.lean`
proves `SpreadARW`.

The text is `results/07-subcritical-behavior/spread.tex`, SHA256 a1a44142240199b0, Theorem `t:main`, l.60-77, with the
definitions of l.45-58. "l." are its line numbers.

Where the statements differ from the text:
* activated random walk only (the text treats the stochastic sandpile too);
* dimension `d ≥ 2` (the text has `d ≥ 1`);
* `ρ_c` is `ArwDensity.rhoC`, the supremum of the Poisson means at which the number of
  instructions used at the origin of the boxes is tight. The text takes the supremum of the
  means at which the odometer of `ℤ^d` is finite almost surely; the two agree by
  `ArwDensity.fixates_iff_odometer_lt_top`;
* `π_V` of the text is the finite law `ArwMonotonicity.wired`, the only stationary law of the
  driven chain (`ArwDensity.driven_stationary`);
* the odometer `u` of `ℤ^d` is the supremum over finite sets of sites (`ArwDensity.odometer`);
  where the number of instructions is infinite `u` is read as `⊤` (the limit of the text agrees
  almost surely, each list having infinitely many jumps);
* "some particle leaves `B_{2R}`" is read as: some instruction is used outside `B_{2R}`;
* the probabilities are outer measures, so no measurability is claimed;
* the positivity `ρ_c > 0` and `ρ_c ≤ 1` are part of the statement.
-/
import ArwDensity.Defs

open MeasureTheory ArwMonotonicity ArwDensity
open scoped NNReal ENNReal Classical

namespace ArwSpread

/-- `u(x)`: the number of jumps from `x` when `ℤ^d` is stabilized (l.50-53). Sleep instructions
are not counted. -/
noncomputable def jumpsInf (d : ℕ) (ω : Stacks d) (x : Site d) : ℕ∞ :=
  if odometer d ω x = ⊤ then ⊤ else (jumpsOut d ω x (odometer d ω x).toNat : ℕ∞)

/-- The same data with no particle outside `B_R`. -/
def cutInput (d R : ℕ) (ω : Stacks d) : Stacks d :=
  (fun x => if x ∈ box d R then ω.1 x else 0, ω.2)

/-- Part (i), l.63-66: for every `R ≥ 1` the density under `π_{B_R}` is further than `δ` from
`ρ_c` with probability at most `C exp(-c |B_R|)`. -/
def Concentration (d : ℕ) (lam : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C c : ℝ, 0 < c ∧ ∀ R : ℕ, 1 ≤ R →
    boxFluct d lam R (rhoC d lam) δ ≤ C * Real.exp (-c * ((box d R).card : ℝ))

/-- Part (ii), l.67-70: below `ρ_c` the odometer at the origin has a stretched exponential tail. -/
def OdometerTail (d : ℕ) (lam : ℝ) : Prop :=
  ∀ p : ℝ≥0, p < rhoC d lam → ∃ C c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
    stackMeasure d lam p {ω | (k : ℕ∞) ≤ jumpsInf d ω 0}
      ≤ ENNReal.ofReal (C * Real.exp (-c * Real.sqrt k))

/-- "In particular, `u(0)` has finite moments of every order" (l.71). -/
def OdometerMoments (d : ℕ) (lam : ℝ) : Prop :=
  ∀ p : ℝ≥0, p < rhoC d lam → ∀ n : ℕ,
    ∫⁻ ω, (ENat.toENNReal (jumpsInf d ω 0)) ^ n ∂stackMeasure d lam p < ⊤

/-- Part (iii), l.72-75: from Poisson(`p`) input on `B_R` and nothing outside, the probability
that some particle leaves `B_{2R}` is at most `C exp(-c R)`. -/
def Confinement (d : ℕ) (lam : ℝ) : Prop :=
  ∀ p : ℝ≥0, p < rhoC d lam → ∃ C c : ℝ, 0 < c ∧ ∀ R : ℕ, 1 ≤ R →
    stackMeasure d lam p {ω | ∃ x ∉ box d (2 * R), odometer d (cutInput d R ω) x ≠ 0}
      ≤ ENNReal.ofReal (C * Real.exp (-c * R))

/-- Theorem `t:main` of `spread.tex` for activated random walk. -/
def SpreadARW : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 2 ≤ d → 0 < lam →
    0 < rhoC d lam ∧ rhoC d lam ≤ 1 ∧
      Concentration d lam ∧ OdometerTail d lam ∧ OdometerMoments d lam ∧ Confinement d lam

end ArwSpread
