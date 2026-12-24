/-
The two statements of the module `Threshold/Corollaries.lean` (this library) that the statements of the challenge
use, restated under their library names. The code is copied from that module, and the comparator rejects the
solution if a definition used by a statement differs.
-/
import ArwThresholdAudit.Vocabulary.ThresholdStatements

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwThreshold

/-! ## The statements -/

/-- Above the threshold by `C / d`, the survival probability is of the order of the distance to the
threshold. The first conjunct under `∀ d` shows that the range of densities is not empty. -/
def ThetaNearThresholdStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ c C C' : ℝ, 0 < c ∧ 0 < C ∧ 0 < C' ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    rhoStar d lam + C / d < 1 ∧
    ∀ ρ ∈ Set.Icc (rhoStar d lam + C / d) 1,
      c * (ρ - rhoStar d lam) ≤ theta d lam ρ ∧ theta d lam ρ ≤ C' * (ρ - rhoStar d lam)

/-- The two tails at the threshold. -/
def CriticalAtThresholdStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∀ A : ℝ, 0 < A →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ A * (d : ℝ) ^ 2 →
        (c * (n : ℝ) ^ (-(1 / 2) : ℝ)
            ≤ (law d lam (rhoStar d lam)).real {ω | (n : ℕ∞) ≤ R ω} ∧
          (law d lam (rhoStar d lam)).real {ω | (n : ℕ∞) ≤ R ω}
            ≤ C * (n : ℝ) ^ (-(1 / 2) : ℝ)) ∧
        (c * (n : ℝ) ^ (-(1 / 2) : ℝ)
            ≤ (law d lam (rhoStar d lam)).real {ω | (n : ℕ∞) ≤ J ω} ∧
          (law d lam (rhoStar d lam)).real {ω | (n : ℕ∞) ≤ J ω}
            ≤ C * (n : ℝ) ^ (-(1 / 2) : ℝ))

end ArwThreshold
