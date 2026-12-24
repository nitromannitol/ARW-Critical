/-
The strict lower bound for the stochastic sandpile in every dimension, from the identification in
dimension one, the bound for the driven density, fixation below the bound on the line, and the
proved theorem for `d ≥ 2`.
-/
import HighDim.One.Statements
import HighDim.Ident.Theorem

open ArwPoint
open scoped NNReal

namespace ArwHighDim.One

/-- `StrictFixation` and `StrictBound`, for every `d ≥ 1`. -/
theorem strictAll_of (hI : IdentSSMOne) (hb : DrivenBoundAll) (hf : FixOne) :
    StrictFixation ∧ StrictBound := by
  constructor
  · intro d hd r hr
    rcases eq_or_lt_of_le hd with h | h
    · subst h
      exact hf r hr
    · exact strictTwo_holds.1 d h r hr
  · intro d hd
    rcases eq_or_lt_of_le hd with h | h
    · subst h
      obtain ⟨ρ, hρ, hc, heq⟩ := hI
      rw [← heq]
      exact hb 1 le_rfl ρ hρ hc
    · exact strictTwo_holds.2 d h

end ArwHighDim.One
