import FinalRotors.Statements
import AlignedRotor.Process

/-!
# The density for the process which releases one particle after another
-/

namespace FinalRotors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor Filter Topology

theorem finalRotorDensityProcess_of (h : finalRotorDensity) : finalRotorDensityProcess := by
  choose A hA hagg using alignedRelease_holds.2
  have hset : ∀ n, {x | (released n).σ x = 1} = A n := by
    intro n
    ext x
    show (released n).σ x = 1 ↔ x ∈ A n
    rw [hA n]
    by_cases hx : x ∈ A n
    · simp [hx]
    · simp [hx]
  unfold finalRotorDensityProcess
  simp only [hset]
  exact (h.2 A (fun n => (released n).used) hagg).2

end FinalRotors

#print axioms FinalRotors.finalRotorDensityProcess_of
