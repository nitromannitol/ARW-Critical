/-
Subcritical stochastic sandpile: concentration of the stationary density, the tail of the odometer
and confinement into an empty exterior.

Definitions and statements as `def ... : Prop`.

The text is `results/07-subcritical-behavior/spread.tex` of this repository at commit 192a3acc77ab,
Theorem `t:main`, l.60-77, with the definitions of l.45-58. "l." are its line numbers.

Where the statements differ from the text:
* the stochastic sandpile only; `lean/arw-spread` treats activated random walk;
* dimension `d ≥ 2` (the text has `d ≥ 1`);
* `ρ_c` is `ArwPoint.rhoCS`, the supremum of the Poisson means at which the jump odometer of the
  origin is finite almost surely, as in the text;
* `π_V` is not a definition here: part (i) says that the driven chain on `B_R` has exactly one
  stationary law, and the bound is for every stationary law;
* the odometer `u` of `ℤ^d` is the supremum over finite sets of sites of the number of jumps
  (`ArwPoint.sOdometer`); every toppling counts as two jumps;
* the probabilities are outer measures, so no measurability is claimed;
* the positivity `ρ_c > 0` and `ρ_c ≤ 1` are part of the statement.
-/
import HighDim.Ident.Pieces
import Thermodynamic.Sandpile.Statements

open MeasureTheory ArwMonotonicity ArwDensity ArwPoint ArwHighDim
open scoped NNReal ENNReal Classical

namespace SandpileSpread

/-- The same data with no particle outside `B_R`. -/
def sCut (d R : ℕ) (ω : SStacks d) : SStacks d :=
  (fun x => if x ∈ box d R then ω.1 x else 0, ω.2)

/-- Some particle leaves `B_n`: when `ℤ^d` is stabilized, one of the jumps from a site of `B_n`
ends outside `B_n`. -/
def SLeaves (d n : ℕ) (ω : SStacks d) : Prop :=
  ∃ y ∈ box d n, ∃ k : ℕ, (k : ℕ∞) < sOdometer d ω y ∧ nbr y (ω.2 y k) ∉ box d n

/-- Part (i), l.63-66: the driven chain on `B_R` has exactly one stationary law, and for `R ≥ 1`
the density under it is further than `δ` from `ρ` with probability at most `C exp(-c |B_R|)`. -/
def ConcentrationAt (d : ℕ) [NeZero d] (ρ : ℝ) : Prop :=
  (∀ R : ℕ, ∃! p : (box d R → Bool) → ℝ, ArwThermodynamic.Sandpile.IsStationary p) ∧
  ∀ δ : ℝ, 0 < δ → ∃ C c : ℝ, 0 < c ∧ ∀ R : ℕ, 1 ≤ R →
    ∀ p : (box d R → Bool) → ℝ, ArwThermodynamic.Sandpile.IsStationary p →
      ∑ x ∈ Finset.univ.filter
          (fun x : box d R → Bool => δ < |(occ x : ℝ) / ((box d R).card : ℝ) - ρ|), p x
        ≤ C * Real.exp (-c * ((box d R).card : ℝ))

/-- Part (ii), l.67-70: below `ρ_c` the odometer at the origin has a stretched exponential tail. -/
def OdometerTailS (d : ℕ) [NeZero d] : Prop :=
  ∀ p : ℝ≥0, p < rhoCS d → ∃ C c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
    sLaw d p {ω | (k : ℕ∞) ≤ sOdometer d ω 0} ≤ ENNReal.ofReal (C * Real.exp (-c * Real.sqrt k))

/-- "In particular, `u(0)` has finite moments of every order" (l.71). -/
def OdometerMomentsS (d : ℕ) [NeZero d] : Prop :=
  ∀ p : ℝ≥0, p < rhoCS d → ∀ n : ℕ,
    ∫⁻ ω, (ENat.toENNReal (sOdometer d ω 0)) ^ n ∂sLaw d p < ⊤

/-- Part (iii), l.72-75: from Poisson(`p`) input on `B_R` and nothing outside, the probability that
some particle leaves `B_{2R}` is at most `C exp(-c R)`. -/
def ConfinementS (d : ℕ) [NeZero d] : Prop :=
  ∀ p : ℝ≥0, p < rhoCS d → ∃ C c : ℝ, 0 < c ∧ ∀ R : ℕ, 1 ≤ R →
    sLaw d p {ω | SLeaves d (2 * R) (sCut d R ω)} ≤ ENNReal.ofReal (C * Real.exp (-c * R))

/-- Theorem `t:main` of `spread.tex` for the stochastic sandpile. -/
def SpreadSandpile : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d →
    0 < rhoCS d ∧ rhoCS d ≤ 1 ∧
      ConcentrationAt d (rhoCS d) ∧ OdometerTailS d ∧ OdometerMomentsS d ∧ ConfinementS d

end SandpileSpread
