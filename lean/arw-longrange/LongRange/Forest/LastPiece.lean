/-
The weight of a pair whose later step is unread: bound two factors of the cube by `2ε`, and what is
left is the second convolution power.
-/
import LongRange.StageBForest

namespace ArwLongrange
namespace Forest

theorem LastPiece_holds : LastPiece := by
  intro G _ _ _ P ε Cw h z
  obtain ⟨h0, -, hsymm, hsum, hle, -, hconv⟩ := h
  have hε : 0 ≤ ε := by linarith [h0 0, hle 0]
  have h1 : ∀ x, convPow P 1 x = P x := fun x => by
    simp only [convPow, tsum_fintype, sub_eq_zero, mul_ite, mul_one, mul_zero]
    simp
  have h2 : ∑ y, P y * P (z + y) = convPow P 2 (-z) := by
    rw [show convPow P 2 (-z) = ∑' y, P y * convPow P 1 (-z - y) from rfl, tsum_fintype]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [h1, ← hsymm (z + y), neg_add, sub_eq_add_neg]
  calc ∑ y, P y * P (z + y) ^ 3
      ≤ ∑ y, (2 * ε) ^ 2 * (P y * P (z + y)) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [show P y * P (z + y) ^ 3 = P (z + y) ^ 2 * (P y * P (z + y)) by ring]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 _) (hle _) 2)
          (mul_nonneg (h0 _) (h0 _))
    _ = (2 * ε) ^ 2 * convPow P 2 (-z) := by rw [← Finset.mul_sum, h2]
    _ ≤ (2 * ε) ^ 2 * (Cw * ε ^ 2) :=
        mul_le_mul_of_nonneg_left (hconv 2 one_le_two le_rfl _) (sq_nonneg _)
    _ = 4 * Cw * ε ^ 4 := by ring

end Forest
end ArwLongrange
