/-
Spread below the critical density in every dimension `d ≥ 1`, activated random walk and stochastic
sandpile, and the localization theorem for `d ≥ 1`. The public statements have `2 ≤ d`; the texts
(`spread.tex`, l.60-77, and `localization.tex`, l.66-81, both of 14 December 2026) have `d ≥ 1`. All
definitions are those of the public folders; only the hypothesis on `d` is different.
-/
import Spread.Statements
import SandpileSpread.Statements
import Localization.Statements

open ArwMonotonicity ArwDensity ArwPoint
open scoped NNReal

namespace SpreadLine

/-- Theorem `t:main` of `spread.tex` for activated random walk, every `d ≥ 1`. -/
def SpreadARWAll : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam →
    0 < rhoC d lam ∧ rhoC d lam ≤ 1 ∧
      ArwSpread.Concentration d lam ∧ ArwSpread.OdometerTail d lam ∧
      ArwSpread.OdometerMoments d lam ∧ ArwSpread.Confinement d lam

/-- Theorem `t:main` of `spread.tex` for the stochastic sandpile, every `d ≥ 1`. -/
def SpreadSandpileAll : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d →
    0 < rhoCS d ∧ rhoCS d ≤ 1 ∧
      SandpileSpread.ConcentrationAt d (rhoCS d) ∧ SandpileSpread.OdometerTailS d ∧
      SandpileSpread.OdometerMomentsS d ∧ SandpileSpread.ConfinementS d

/-- Theorem `t:main` of `localization.tex` for activated random walk, every `d ≥ 1`. -/
def LocalizationAll : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ β : ℝ, 0 < β ∧
    ∀ (lam : ℝ), 0 < lam → ∀ p : ℝ≥0, 0 < p → p < rhoC d lam →
      ArwLocalization.Conclusions d lam p β

end SpreadLine
