/-
The numbers at the end of the proof of the strict lower bound (l.253): `-d² log (fac d) ≥ 3/4`
in every dimension, by numbers for `d = 1` and from `a ≥ 7/(8d)` for `d ≥ 2`.
-/
import HighDim.Strict.Pieces

namespace ArwHighDim.Strict

/-- **S13** (l.253). -/
theorem Numbers_holds : Numbers := by
  intro d hd
  have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he2 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
  have h4 : Real.exp (-4) ≤ 1 / 49 := by
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he1.le 4)
  have h0 := Real.exp_pos (-4)
  rcases hd.eq_or_lt with rfl | hd2
  · have hfac : fac 1 = 1 - (1 - Real.exp (-4)) * (9 / 16) := by
      unfold fac hit; norm_num
    have hpos : 0 < fac 1 := by rw [hfac]; linarith
    have h3 : Real.exp (3 / 4) ≤ 49 / 22 := by
      refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
      have : Real.exp (3 / 4) ^ 4 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      rw [this]
      exact le_trans (pow_le_pow_left₀ (Real.exp_pos 1).le he2.le 3) (by norm_num)
    have hlog : Real.log (fac 1) ≤ -(3 / 4) := by
      rw [Real.log_le_iff_le_exp hpos, Real.exp_neg]
      have h22 : fac 1 ≤ (49 / 22 : ℝ)⁻¹ := by
        rw [hfac, inv_div]; linarith
      exact h22.trans (inv_anti₀ (Real.exp_pos _) h3)
    simp only [Nat.cast_one, one_pow, one_mul]
    linarith
  · have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    have hd0 : (0 : ℝ) < d := by linarith
    set a := hit (2 * d) with ha
    have hda : (d : ℝ) * a = 1 - 1 / (4 * d) := by
      rw [ha]; unfold hit; field_simp; ring
    have h78 : 7 / 8 ≤ (d : ℝ) * a := by
      rw [hda]
      have : 1 / (4 * (d : ℝ)) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have ha0 : 0 ≤ a := by
      by_contra h
      have := mul_neg_of_pos_of_neg hd0 (not_le.mp h)
      linarith
    have ha1 : a ≤ 1 := by
      rw [ha]; unfold hit
      nlinarith [sq_nonneg (1 - 1 / (2 * (d : ℝ)))]
    have hsq : 49 / 64 ≤ ((d : ℝ) * a) ^ 2 := by nlinarith
    set x := (1 - Real.exp (-4)) * a ^ 2 with hx
    have hfac : fac d = 1 - x := rfl
    have hx1 : x < 1 := by
      have : a ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hlog : Real.log (fac d) ≤ -x := by
      rw [hfac]
      have := Real.log_le_sub_one_of_pos (show 0 < 1 - x by linarith)
      linarith
    have h34 : 3 / 4 ≤ (d : ℝ) ^ 2 * x := by
      have hm : (48 / 49 : ℝ) * (49 / 64) ≤ (1 - Real.exp (-4)) * ((d : ℝ) * a) ^ 2 :=
        mul_le_mul (by linarith) hsq (by norm_num) (by linarith)
      have he : (d : ℝ) ^ 2 * x = (1 - Real.exp (-4)) * ((d : ℝ) * a) ^ 2 := by rw [hx]; ring
      rw [he]
      linarith
    have := mul_le_mul_of_nonneg_left hlog (sq_nonneg (d : ℝ))
    nlinarith

end ArwHighDim.Strict
