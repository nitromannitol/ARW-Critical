/-
The final heights on the outer part of the axis, where the gap vanishes.
-/
module

public import DimRed.Later.PointBasic

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

theorem axisHeight_holds : RadFacts → SourceMonotone → AxisHeight := by
  intro hR hS n J a s hrad hsJ hsR hF hgap
  have hx0 : (![(rad 2 n : ℤ) - s, 0] : Site 2) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp at this
    omega
  rw [point_sig, point_source_of_ne n hx0, point_lap]
  have e1 : (rad 2 n : ℤ) - s + 1 = (rad 2 n : ℤ) - ((s : ℤ) - 1) := by ring
  have e2 : (rad 2 n : ℤ) - s - 1 = (rad 2 n : ℤ) - ((s : ℤ) + 1) := by ring
  rw [e1, e2]
  have key : 2 + (pu n ((s : ℤ) - 1) 0 + pu n ((s : ℤ) + 1) 0 + pu n s (0 + 1) + pu n s (0 - 1)
      - 4 * pu n s 0) = if s = a ∧ 1 ≤ s then 2 else 3 := by
    rw [zero_add, zero_sub, point_pu_neg hS]
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · have hm : pu n (-1) 0 = 0 := by
        have h1 := point_pu_nonneg n (-1) 0
        by_contra h
        have h2 := (hR n).2.1 ![(rad 2 n : ℤ) - (-1), 0] (show 0 < pu n (-1) 0 by omega) 0
        simp only [Matrix.cons_val_zero] at h2
        rw [abs_of_nonneg (by omega)] at h2
        omega
      subst h0
      simp only [Nat.cast_zero, zero_sub, zero_add, point_pu_zero hR, hm, (hR n).2.2 hrad]
      simp
    · have hg := hgap h0
      have F0 := hF (s - 1) (by omega)
      have F1 := hF s (by omega)
      have F2 := hF (s + 1) (by omega)
      have c0 : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
      have c2 : ((s + 1 : ℕ) : ℤ) = (s : ℤ) + 1 := by push_cast; ring
      rw [c0] at F0
      rw [c2] at F2
      have t1 := point_tri_succ (s : ℤ)
      have t2 := point_tri_pred (s : ℤ)
      split_ifs <;> omega
  exact key

end DimRed.Later
