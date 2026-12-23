import FinalRotors.R0

/-!
# The sizes of the squares and of the periods for large radius
-/

namespace FinalRotors

open LaplacianGrowth AlignedRotor Filter Topology Complex

theorem S0_bounds {r : ℝ} (hr : 1 ≤ r) :
    1 ≤ S0 r ∧ S0 r ≤ r ^ ((1 : ℝ) / 20) ∧ r ^ ((1 : ℝ) / 20) ≤ 2 * S0 r := by
  have h1 : (1 : ℝ) ≤ r ^ ((1 : ℝ) / 20) := Real.one_le_rpow hr (by norm_num)
  have hpos : (0 : ℝ) < r ^ ((1 : ℝ) / 20) := lt_of_lt_of_le one_pos h1
  set x := Real.logb 2 (r ^ ((1 : ℝ) / 20)) with hx
  have hx0 : 0 ≤ x := Real.logb_nonneg one_lt_two h1
  have h2x : (2 : ℝ) ^ x = r ^ ((1 : ℝ) / 20) :=
    Real.rpow_logb two_pos (by norm_num) hpos
  have hS : S0 r = (2 : ℝ) ^ ((⌊x⌋ : ℤ) : ℝ) := by
    rw [Real.rpow_intCast]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hS]
    exact Real.one_le_rpow one_le_two (by exact_mod_cast Int.floor_nonneg.2 hx0)
  · rw [hS, ← h2x]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (Int.floor_le x)
  · rw [hS, ← h2x]
    have h : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ (((⌊x⌋ : ℤ) : ℝ) + 1) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (Int.lt_floor_add_one x).le
    rwa [Real.rpow_add two_pos, Real.rpow_one, mul_comm] at h

theorem zdNorm_le_of_mem_boxAt {c : ℂ} {L : ℝ} {x : Fin 2 → ℤ} (hx : x ∈ boxAt c L) :
    zdNorm x ≤ ‖c‖ + L ∧ (x = 0 → ‖c‖ ≤ L) := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hre : |(x 0 : ℝ) - c.re| ≤ L / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have him : |(x 1 : ℝ) - c.im| ≤ L / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  set w : ℂ := ⟨(x 0 : ℝ), (x 1 : ℝ)⟩ with hw
  have hnorm : zdNorm x = ‖w‖ := by
    rw [Complex.norm_def, Complex.normSq_apply, hw]
    unfold zdNorm
    rw [Fin.sum_univ_two, sq, sq]
  have hdiff : ‖w - c‖ ≤ L := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im]
    show |(x 0 : ℝ) - c.re| + |(x 1 : ℝ) - c.im| ≤ L
    linarith
  refine ⟨?_, fun h0 => ?_⟩
  · rw [hnorm]
    have := norm_le_norm_add_norm_sub' w c
    linarith
  · have hw0 : w = 0 := by
      apply Complex.ext <;> simp [hw, h0]
    rwa [hw0, zero_sub, norm_neg] at hdiff

theorem Scales_holds : Scales := by
  intro C
  have e1 : ∀ᶠ r : ℝ in atTop, C ≤ r ^ ((1 : ℝ) / 1000) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop C
  have e2 : ∀ᶠ r : ℝ in atTop, (22 : ℝ) ≤ r ^ ((1 : ℝ) - 1 / 10 ^ 6 - 1 / 10) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop 22
  filter_upwards [e1, e2, eventually_ge_atTop (1 : ℝ)] with r hC h22 hr
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  obtain ⟨hS1, hSle, hSge⟩ := S0_bounds hr
  set a : ℝ := r ^ ((1 : ℝ) / 20) with ha
  set b : ℝ := r ^ ((1 : ℝ) / 10) with hb
  have hab : a * a = b := by
    rw [ha, hb, ← Real.rpow_add hr0]
    norm_num
  have ha1 : 1 ≤ a := Real.one_le_rpow hr (by norm_num)
  have hb1 : 1 ≤ b := Real.one_le_rpow hr (by norm_num)
  have hab' : a ≤ b := Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  have hCb : C ≤ b := hC.trans (Real.rpow_le_rpow_of_exponent_le hr (by norm_num))
  have hsqle : S0 r ^ 2 ≤ b := by
    rw [← hab, sq]
    exact mul_le_mul hSle hSle (by linarith) (by linarith)
  have hsqge : b ≤ 4 * S0 r ^ 2 := by
    rw [← hab]
    nlinarith
  have hC5 : C * r ^ ((1 : ℝ) / 500) ≤ b := by
    refine (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hr0.le _)).trans ?_
    rw [← Real.rpow_add hr0]
    exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  refine ⟨hS1, hC, by linarith, by nlinarith, fun z hz => ?_⟩
  have hbig : 22 * b ≤ r * cutInv r := by
    have h : r * cutInv r = r ^ ((1 : ℝ) - 1 / 10 ^ 6 - 1 / 10) * b := by
      unfold cutInv
      rw [hb, ← Real.rpow_add hr0]
      conv_lhs => arg 1; rw [← Real.rpow_one r]
      rw [← Real.rpow_add hr0]
      congr 1
      ring
    rw [h]
    exact mul_le_mul_of_nonneg_right h22 (by linarith)
  have hnorm : ‖(r : ℂ) * z‖ = r * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hlo : r * cutInv r ≤ r * ‖z‖ := mul_le_mul_of_nonneg_left hz.1 hr0.le
  have hhi : r * ‖z‖ ≤ r - r * cutInv r := by
    have := mul_le_mul_of_nonneg_left hz.2 hr0.le
    linarith
  refine ⟨fun x hx => ?_, fun h0 => ?_⟩
  · have h := (zdNorm_le_of_mem_boxAt hx).1
    rw [hnorm] at h
    show zdNorm x < r - C
    linarith
  · have h := (zdNorm_le_of_mem_boxAt h0).2 rfl
    rw [hnorm] at h
    linarith

end FinalRotors

#print axioms FinalRotors.Scales_holds
