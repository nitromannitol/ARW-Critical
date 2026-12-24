/-
The expansion of the fixation threshold of the stochastic sandpile to every finite order, with its
coefficients through the second order: the expansion of the driven density, and the theorem that the
driven density is the threshold.
-/
import HighDim.Ident.Theorem
import HighDim.SSMTheorem

open Filter ArwPoint

namespace ArwHighDim

/-- The expansion for the fixation threshold of the stochastic sandpile, with no hypothesis left. -/
theorem mainSSMExpansion_holds : MainSSMExpansion := by
  obtain ⟨a, ha, ρ, hρ, h⟩ := drivenSSMExpansion_holds
  refine ⟨a, ha, fun J => ?_⟩
  obtain ⟨C, hC⟩ := hρ J
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 2] with d hd h2
  have : NeZero d := ⟨by omega⟩
  obtain ⟨hI, hc⟩ := h d h2
  have e : ρ d = (rhoCS d : ℝ) := identSSM_holds d h2 (ρ d) hI hc
  rw [e] at hd
  exact hd

end ArwHighDim
