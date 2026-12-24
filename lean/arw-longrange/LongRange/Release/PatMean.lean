/-
Two facts on the mean over the initial pattern: the pattern weights add up to one, and `pmean` is
linear in the function which is read on the final state.
-/
import LongRange.StageBReleaseModel
import LongRange.StageBStepOneEndRoot
import LongRange.StepOne.StabSpecAt
import LongRange.StepOne.StabUniqueAt

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The weights of the initial patterns add up to one. -/
theorem sum_patWeight (r : ℝ) : ∑ a : V → Bool, patWeight r a = 1 := by
  unfold patWeight
  rw [← Fintype.prod_sum (fun (_ : V) (b : Bool) => if b then r else 1 - r)]
  simp

/-- The mean over the initial pattern of the mean after stabilization is linear. -/
theorem pmean_sum {N : Data V} (hN : Admissible N) (r : ℝ) (β : V → ℕ) {θ : V → ℕ}
    (hθ : ∀ i, 1 ≤ θ i) (W : Finset V) {ι : Type*} (t : Finset ι) (c : ι → ℝ)
    (f : ι → Conf V → ℝ) :
    pmean N r β θ W (fun ζ => ∑ k ∈ t, c k * f k ζ) = ∑ k ∈ t, c k * pmean N r β θ W (f k) := by
  have h : ∀ η : Conf V, StepOne.stabAt N θ W (fun ζ => ∑ k ∈ t, c k * f k ζ) η =
      ∑ k ∈ t, c k * StepOne.stabAt N θ W (f k) η := by
    intro η
    rw [StepOne.stabAt_sum StepOne.StabSpecAt_holds StepOne.StabUniqueAt_holds hN hθ t
      (fun k ζ => c k * f k ζ) η]
    exact Finset.sum_congr rfl fun k _ =>
      StepOne.stabAt_smul StepOne.StabSpecAt_holds StepOne.StabUniqueAt_holds hN hθ (c k) (f k) η
  unfold pmean
  simp only [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring

end Release
end StageB
end ArwLongrange
