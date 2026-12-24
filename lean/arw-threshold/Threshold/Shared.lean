/-
Statements of lemmas which are used in several places.
-/
import Threshold.Pieces

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwThreshold

/-- The `j`-th jump instruction and the deletion of the sleeps at a finite set are measurable. -/
def NoSleepMeasurable : Prop :=
  ∀ d : ℕ, (∀ (x : Site d) (j : ℕ), Measurable fun ω : Env d => nthJump ω x j) ∧
    ∀ W : Finset (Site d), Measurable (noSleep W : Env d → Env d)

/-- It gives the two conjuncts of `EdgeJumpsPiece` about these maps. -/
example (h : EdgeJumpsPiece) (d : ℕ) (hd : 1 ≤ d) :
    (∀ (x : Site d) (j : ℕ), Measurable fun ω : Env d => nthJump ω x j) ∧
      ∀ W : Finset (Site d), Measurable (noSleep W : Env d → Env d) := by
  have h' := h d 1 0 hd one_pos ⟨le_rfl, zero_le_one⟩
  exact ⟨h'.1, h'.2.2.2.1⟩

end ArwThreshold
