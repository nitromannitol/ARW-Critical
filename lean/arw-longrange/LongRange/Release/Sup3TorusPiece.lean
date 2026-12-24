/-
The third convolution power of the torus step law (lines 97-99 of the text).
-/
import LongRange.StageBReleasePair

set_option autoImplicit false

namespace ArwLongrange.StageB.Release

namespace Sup3Torus

/-- The sum over paths of three steps is the third convolution power at the difference. -/
lemma tripleSum (G : Type) [Fintype G] [DecidableEq G] [AddCommGroup G] (P : G → ℝ) (x y : G) :
    ∑ a, ∑ b, P (a - x) * P (b - a) * P (y - b) = convPow P 3 (y - x) := by
  have h1 : ∀ v, convPow P 1 v = P v := fun v => by
    simp [convPow, tsum_fintype, sub_eq_zero]
  have h3 : ∀ z, convPow P 3 z = ∑ u, P u * ∑ t, P t * P (z - u - t) := fun z => by
    change ∑' u, P u * (∑' t, P t * convPow P 1 (z - u - t)) = _
    simp only [tsum_fintype, h1]
  rw [h3, ← Equiv.sum_comp (Equiv.addRight x)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine (Equiv.sum_comp (Equiv.addRight (u + x)) _).symm.trans
    (Finset.sum_congr rfl fun t _ => ?_)
  simp only [Equiv.coe_addRight]
  have e : y - (t + (u + x)) = y - x - u - t := by abel
  rw [add_sub_cancel_right, add_sub_cancel_right, e, mul_assoc]

end Sup3Torus

theorem Sup3TorusPiece_holds : Sup3TorusPiece := by
  intro hM hT d hd
  obtain ⟨h1, h2⟩ := hT hM d hd
  obtain ⟨C, -, h3⟩ := h2 3 (by norm_num)
  refine ⟨max C 1, 1 / 4, le_max_right _ _, by norm_num, fun α hα => ?_⟩
  obtain ⟨N₀, hN⟩ := h1 α hα
  refine ⟨N₀, fun N _ hN0 hodd x y => ?_⟩
  obtain ⟨e1, e2, -⟩ := hN N hN0 hodd
  obtain ⟨-, c, _, hc, -, h⟩ := hM d hd
  have heps : 0 ≤ eps d α := (mul_nonneg hc.le hα.1.le).trans (h α hα).1
  rw [Sup3Torus.tripleSum (Torus d N) (fun z => torusStep α z) x y]
  exact ((h3 α hα N hodd e2).1 (y - x)).2.trans (mul_le_mul (le_max_left _ _)
    (pow_le_pow_left₀ heps e1 3) (pow_nonneg heps 3) (zero_le_one.trans (le_max_right _ _)))

end ArwLongrange.StageB.Release
