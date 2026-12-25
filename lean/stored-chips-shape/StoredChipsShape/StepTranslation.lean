import StoredChipsShape.Claims

/-! # Translating a step function by whole cells

The integral of a step function on the cells of mesh `1 / L` against a function does not change if
both are translated by the same number of cells. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

private lemma stepShift_cell {d : ℕ} {L : ℝ} (hL : 0 < L) (x : Pt d) (v : Site d) :
    cellOf L (x + L⁻¹ • toPt v) = cellOf L x + v := by
  funext k
  have h : L * (x + L⁻¹ • toPt v) k = L * x k + (v k : ℝ) := by
    change L * (x k + L⁻¹ * (v k : ℝ)) = L * x k + (v k : ℝ)
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
  change ⌊L * (x + L⁻¹ • toPt v) k⌋ = ⌊L * x k⌋ + v k
  rw [h, Int.floor_add_intCast]

theorem integral_step_shift :
    ∀ {d : ℕ} (L : ℝ), 0 < L → ∀ (η : Site d → ℝ) (φ : Pt d → ℝ) (v : Site d),
    ∫ x : Pt d, η (cellOf L x) * φ x
      = ∫ x : Pt d, η (cellOf L x + v) * φ (x + L⁻¹ • toPt v) := by
  intro d L hL η φ v
  rw [← integral_add_right_eq_self (fun x => η (cellOf L x) * φ x) (L⁻¹ • toPt v)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [stepShift_cell hL]

end HeightStacks.Shape
