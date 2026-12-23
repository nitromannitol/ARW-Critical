/-
Symmetry in final rotors, the initial bound: the second moments of the three kernels, from
`integral_sq_kern0`.
-/
import FinalRotors.I2
import FinalRotors.E2a

namespace FinalRotors

open MeasureTheory

theorem i2_moments_holds : i2_moments := by
  intro Cst hC
  have hM := E2a.M2_nonneg
  refine ⟨2 * E2a.M2 * (1 + Cst) + 2048 * E2a.M2, fun σ hσ hσ1 hh => ?_⟩
  have h32 : (0 : ℝ) < 32 := by norm_num
  have hCM : 0 ≤ Cst * E2a.M2 := mul_nonneg hC hM
  refine ⟨?_, ?_, ?_⟩
  · have split : (fun u : ℂ => ‖u‖ ^ 2 * kern Cst σ .sharp u)
        = fun u => (1 - Cst * σ ^ 2) * (‖u‖ ^ 2 * kern0 σ u) + Cst * σ ^ 2 * (‖u‖ ^ 2 * kern0 1 u) := by
      funext u
      simp only [kern]
      ring
    have h1 : (1 - Cst * σ ^ 2) * (2 * σ ^ 2 * E2a.M2) ≤ 2 * σ ^ 2 * E2a.M2 :=
      mul_le_of_le_one_left (mul_nonneg (by positivity) hM)
        (sub_le_self _ (mul_nonneg hC (sq_nonneg σ)))
    rw [msec, split, integral_add ((E2a.integrable_sq_kern0 hσ).const_mul _)
        ((E2a.integrable_sq_kern0 one_pos).const_mul _),
      integral_const_mul, integral_const_mul, E2a.integral_sq_kern0 hσ, E2a.integral_sq_kern0 one_pos]
    nlinarith [mul_nonneg hM (sq_nonneg σ)]
  · show ∫ u : ℂ, ‖u‖ ^ 2 * kern0 1 u ≤ _
    rw [E2a.integral_sq_kern0 one_pos]
    nlinarith
  · show ∫ u : ℂ, ‖u‖ ^ 2 * kern0 32 u ≤ _
    rw [E2a.integral_sq_kern0 h32]
    nlinarith

#print axioms i2_moments_holds

end FinalRotors
