/-
The definitions of the module `Spread/Statements.lean` (this library) that the statement of the challenge uses,
restated under their library names. The code is copied from that module, and the comparator rejects the solution if
a definition used by the statement differs.
Line numbers "l." are those of results/07-subcritical-behavior/spread.tex.
-/
import ArwSpreadAudit.Vocabulary.Defs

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

end ArwSpread
