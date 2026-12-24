/-
The inequality which follows from `eq:replacement`: the identity F7 and the bound
`E|u_j - m_j| ≤ C m_j / √n` give `E (∑ b_j (M_j - M*_j))² ≤ C n^{-1/2} ∑ b_j² m_j`.
-/
import ArwInterface.VarModel

open MeasureTheory

namespace ArwInterface

open Process

/-- The two sums of signs are close. -/
theorem signReplaceSmall_holds : SignReplaceSmall := by
  rintro Φ hR ⟨C, hC⟩
  refine ⟨C, fun n b => ⟨(hR n b).1, ?_⟩⟩
  rw [(hR n b).2, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  calc b j ^ 2 * ∫ ω, |(Φ.u n j ω : ℝ) - m n j| ∂Φ.P n
      ≤ b j ^ 2 * (C * (m n j / Real.sqrt n)) :=
        mul_le_mul_of_nonneg_left (hC n j hj).2 (sq_nonneg _)
    _ = C / Real.sqrt n * (b j ^ 2 * m n j) := by ring

end ArwInterface
