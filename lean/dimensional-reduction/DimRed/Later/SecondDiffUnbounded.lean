/-
No bound for the second differences of the odometer is uniform in the size and the time.
-/
module

public import DimRed.Later.CornerStabilizes

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

theorem secondDiffUnbounded_holds (hB : BoundedDataDiff) (hS : CornerStabilizes) :
    SecondDiffUnbounded := by
  intro b C
  set L : ℕ := max 2 ⌈Real.exp (16 * (C + (b : ℝ) / 2 + 1))⌉₊ with hLdef
  have hL : 2 ≤ L := le_max_left _ _
  have hlog : 16 * (C + (b : ℝ) / 2 + 1) ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    refine le_trans (Nat.le_ceil _) ?_
    exact_mod_cast le_max_right 2 _
  obtain ⟨T, hT, _⟩ := hS L b hL
  have hstat := hT (T + 1) (by omega)
  have h := (hB L hL b).2.1
  rw [termOdo_eq_of_stable _ _ T hstat] at h
  refine ⟨L, hL, T, lt_of_lt_of_le ?_ (le_abs_self _)⟩
  linarith

theorem boundedSecondDiffFalse_holds (hB : BoundedDataDiff) (hS : CornerStabilizes) :
    BoundedSecondDiffFalse := by
  intro h
  obtain ⟨C, hC⟩ := h 4
  obtain ⟨L, hL, t, ht⟩ := secondDiffUnbounded_holds hB hS 0 (C : ℝ)
  have hmid : inCube 2 (2 * L - 1) mid := by
    intro i
    have h1 : loCoord (2 * L - 1) ≤ 1 := by unfold loCoord; omega
    have h2 : (1 : ℤ) ≤ hiCoord (2 * L - 1) := by
      unfold hiCoord sideHalf
      have : 1 ≤ (2 * L - 1 + 1) / 2 := by omega
      exact_mod_cast this
    exact ⟨h1, h2⟩
  have hdata : ∀ p : Site 2, 0 ≤ cornerData 0 p ∧ cornerData 0 p ≤ ((4 : ℕ) : ℤ) := by
    intro p
    unfold cornerData
    split_ifs <;> norm_num
  have h1 := hC (2 * L - 1) t (cornerData 0) hdata mid hmid 0
  have h2 := (Int.cast_le (R := ℝ)).mpr h1
  rw [Int.cast_abs] at h2
  exact absurd ht (not_lt.mpr h2)

end DimRed.Later
