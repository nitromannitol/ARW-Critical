/-
The identification of the density in dimension one, with no premise: under the terminal law of the
stacks with alternating bits the density of a long interval concentrates, and the number at which it
concentrates is the critical density `ρ_CS`.
-/
import PairedD1.Density.Concentration
import PairedD1.Density.All

open ArwMonotonicity ArwDensity ArwStacks ArwPoint

namespace ArwPaired

theorem identSSMOne_closed :
    ∃ ρ ∈ Set.Icc (0 : ℝ) 1,
      Concentrates 1 (fun _ => parityBits) ρ ∧ ρ = (ArwPoint.rhoCS 1 : ℝ) := by
  obtain ⟨ρ, hρ, h⟩ := partB_closed
  exact ⟨ρ, hρ, h, partC_closed ρ hρ h⟩

end ArwPaired
