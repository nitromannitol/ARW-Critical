/-
The finer squares inside the subdisk cover a fixed part of the square.

Once the finer squares are small against the radius, the disk of half the radius lies in their union.
-/
import FinalRotors.G9d
import FinalRotors.G9bCond

namespace FinalRotors

open AlignedRotor Complex MeasureTheory
open scoped ENNReal

namespace G9dWin

/-- Two points of one dyadic square of side `2^{-n}` are close. -/
private theorem close_of_dyadOf {n : ℕ} {z w : ℂ} (h : dyadOf n z = dyadOf n w) : ‖z - w‖ ≤ 2 / 2 ^ n := by
  have p : (0 : ℝ) < 2 ^ n := by positivity
  have co : ∀ x y : ℝ, ⌊(2 : ℝ) ^ n * x⌋ = ⌊(2 : ℝ) ^ n * y⌋ → |x - y| ≤ 1 / 2 ^ n := by
    intro x y e
    have h := Int.abs_sub_lt_one_of_floor_eq_floor e
    rw [← mul_sub, abs_mul, abs_of_pos p] at h
    rw [le_div_iff₀ p, mul_comm]
    exact h.le
  have re := co _ _ (congrFun h 0)
  have im := co _ _ (congrFun h 1)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, show (2 : ℝ) / 2 ^ n = 1 / 2 ^ n + 1 / 2 ^ n by ring]
  exact add_le_add re im

end G9dWin

theorem winArea_holds : winArea := by
  intro σ σ0 σ1 D _
  obtain ⟨H0, hH0⟩ := pow_unbounded_of_one_lt (10240 * 4 ^ D / σ ^ 5) (show (1 : ℝ) < 4 by norm_num)
  refine ⟨H0, σ ^ 10 / (10 ^ 7 * 16 ^ D), by positivity, ?_, fun H j hH hj q a z q0 qle _ => ?_⟩
  · rw [div_le_one (by positivity)]
    have s : σ ^ 10 ≤ 1 := pow_le_one₀ σ0.le (by linarith)
    have d : (1 : ℝ) ≤ 16 ^ D := one_le_pow₀ (by norm_num)
    linarith
  set n : ℝ := ‖toC q‖ with hn
  set r : ℝ := σ ^ 5 / (10 * n ^ 2) with hr
  have r0 : 0 < r := by positivity
  set L := sqLevel D j with hL
  set L' := sqLevel D (j + H) with hL'
  have levels : L' = L + 2 * H := by
    rw [hL, hL']
    unfold sqLevel
    omega
  have side : (2 : ℝ) ^ L * (64 * 4 ^ D) = 4 ^ j := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, show (64 : ℝ) = 2 ^ 6 by norm_num, ← pow_add,
      ← pow_add]
    congr 1
    rw [hL]
    unfold sqLevel
    omega
  have e : (1 : ℝ) / 2 ^ L = 64 * 4 ^ D / 4 ^ j := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linarith
  have low : σ ^ 5 / (40 * 4 ^ j) ≤ r := by
    have n2 : n ^ 2 ≤ 4 * 4 ^ j := by
      refine (pow_le_pow_left₀ q0.le qle 2).trans (le_of_eq ?_)
      rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
      congr 1
      ring
    rw [hr]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have fine : (2 : ℝ) / 2 ^ L' ≤ r / 2 := by
    have big : 10240 * 4 ^ D ≤ σ ^ 5 * 4 ^ H := by
      have h := hH0.le.trans (pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 by norm_num) hH)
      rw [div_le_iff₀ (by positivity)] at h
      linarith
    have e2 : (2 : ℝ) / 2 ^ L' = 2 * (1 / 2 ^ L) / 4 ^ H := by
      rw [levels, pow_add, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
      ring
    have h : 2 * (1 / 2 ^ L) / (4 : ℝ) ^ H ≤ σ ^ 5 / (40 * 4 ^ j) / 2 := by
      rw [e, div_le_iff₀ (by positivity)]
      have e3 : σ ^ 5 / (40 * (4 : ℝ) ^ j) / 2 * 4 ^ H = σ ^ 5 * 4 ^ H / (80 * 4 ^ j) := by ring
      rw [e3, show 2 * (64 * (4 : ℝ) ^ D / 4 ^ j) = 10240 * 4 ^ D / (80 * 4 ^ j) by ring]
      exact div_le_div_of_nonneg_right big (by positivity)
    rw [e2]
    linarith
  have inside : Metric.closedBall z (r / 2) ⊆ inner L' (Metric.closedBall z r) := by
    intro lam hlam x hx
    change dyadOf L' x = dyadOf L' lam at hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hlam ⊢
    refine (norm_sub_le_norm_sub_add_norm_sub x lam z).trans ?_
    have := (G9dWin.close_of_dyadOf hx).trans fine
    linarith
  refine le_trans ?_ (measure_mono inside)
  rw [G9bCond.volume_dyad, Complex.volume_closedBall, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have value : σ ^ 10 / (10 ^ 7 * 16 ^ D) * (1 / 2 ^ L) ^ 2
      = 4096 * 1600 / 10 ^ 7 * (σ ^ 5 / (40 * 4 ^ j)) ^ 2 := by
    have d : (16 : ℝ) ^ D = (4 ^ D) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [e, d]
    field_simp
    ring
  rw [value]
  have sq2 := pow_le_pow_left₀ (by positivity) low 2
  have pi3 := Real.pi_gt_three
  have h := mul_le_mul_of_nonneg_left pi3.le (sq_nonneg (r / 2))
  linarith [sq_nonneg r]

end FinalRotors

#print axioms FinalRotors.winArea_holds
