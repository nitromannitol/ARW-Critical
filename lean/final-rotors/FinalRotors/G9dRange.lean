/-
The range of scales, and the shift condition at the scale `S0 r`.
-/
import FinalRotors.G9d

namespace FinalRotors

open AlignedRotor Complex MeasureTheory
open scoped ENNReal

theorem scaleRange_holds : scaleRange := by
  intro D
  filter_upwards [Filter.eventually_ge_atTop ((2 : ℝ) ^ (10000 * (D + 4)))] with r hr
  have r0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  set t := Real.logb 2 r with ht
  have re : (2 : ℝ) ^ t = r := Real.rpow_logb two_pos (by norm_num) r0
  have big : 10000 * ((D : ℝ) + 4) ≤ t := by
    rw [ht, Real.le_logb_iff_rpow_le one_lt_two r0]
    refine le_trans (le_of_eq ?_) hr
    rw [← Real.rpow_natCast]
    push_cast
    rfl
  have D0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have pw : ∀ a : ℝ, r ^ a = (2 : ℝ) ^ (t * a) := fun a => by rw [Real.rpow_mul zero_le_two, re]
  have a1 := Nat.le_ceil (t / 1000)
  have a2 := Nat.ceil_lt_add_one (show 0 ≤ t / 1000 by linarith)
  have b1 := Nat.floor_le (show 0 ≤ t / 500 by linarith)
  have b2 := Nat.lt_floor_add_one (t / 500)
  set j0 := ⌈t / 1000⌉₊ + D with hj0
  set top := ⌊t / 500⌋₊ with htop
  have j0r : (j0 : ℝ) = (⌈t / 1000⌉₊ : ℝ) + D := by
    rw [hj0]
    push_cast
    ring
  have le : j0 ≤ top := by
    have : (j0 : ℝ) ≤ top := by linarith
    exact_mod_cast this
  have mr : ((top - j0 : ℕ) : ℝ) = top - j0 := Nat.cast_sub le
  have many : t / 1000 - D - 2 ≤ ((top - j0 : ℕ) : ℝ) := by
    rw [mr]
    linarith
  refine ⟨j0, top - j0, ?_, ?_, ?_, ?_, ?_, fun j hj hj' => ?_⟩
  · have : (D : ℝ) + 3 ≤ j0 := by linarith
    exact_mod_cast this
  · have : (1 : ℝ) ≤ ((top - j0 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  · have : (j0 : ℝ) + ((top - j0 : ℕ) : ℝ) ≤ 4 * ((top - j0 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  · have e : Real.log r = t * Real.log 2 := by
      rw [ht, Real.logb, div_mul_cancel₀]
      exact (Real.log_pos one_lt_two).ne'
    have l2 := Real.log_two_lt_d9
    have h := mul_le_mul_of_nonneg_left l2.le (show 0 ≤ t by linarith)
    rw [e]
    linarith
  · have h : (2 : ℝ) ^ (3 : ℝ) ≤ 2 ^ (t * (1 / 1000)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    rw [pw]
    refine le_trans ?_ h
    norm_num
  · have lo : (j0 : ℝ) ≤ j := by exact_mod_cast hj
    have hi : (j : ℝ) + 1 ≤ top := by exact_mod_cast (show j + 1 ≤ top by omega)
    constructor
    · rw [pw, ← Real.rpow_natCast 2 D, ← Real.rpow_add two_pos, ← Real.rpow_natCast 2 j]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    · rw [pw, le_div_iff₀ two_pos, ← pow_succ, ← Real.rpow_natCast 2 (j + 1)]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      push_cast
      linarith

theorem shiftAtS0_holds : shiftAtS0 := by
  rintro ⟨C, S1, C0, h⟩
  refine ⟨C, 2 * C, by positivity, ?_⟩
  filter_upwards [(tendsto_rpow_atTop (show (0 : ℝ) < 1 / 20 by norm_num)).eventually_ge_atTop (2 * S1),
    Filter.eventually_gt_atTop (0 : ℝ)] with r big r0
  set u := r ^ ((1 : ℝ) / 20) with hu
  have u0 : 0 < u := Real.rpow_pos_of_pos r0 _
  have half : u / 2 ≤ S0 r := by
    have e : (2 : ℝ) ^ Real.logb 2 u = u := Real.rpow_logb two_pos (by norm_num) u0
    have le : (2 : ℝ) ^ Real.logb 2 u ≤ 2 ^ ((⌊Real.logb 2 u⌋ : ℝ) + 1) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (Int.lt_floor_add_one _).le
    rw [e, Real.rpow_add two_pos, Real.rpow_intCast, Real.rpow_one] at le
    rw [S0, ← hu]
    linarith
  have S : S1 ≤ S0 r := le_trans (by linarith) half
  have set_eq : {lam ∈ usq | ¬ Shift C (S0 r) lam}
      = {lam : ℂ | 0 ≤ lam.re ∧ lam.re < 1 ∧ 0 ≤ lam.im ∧ lam.im < 1 ∧ ¬ Shift C (S0 r) lam} := by
    ext lam
    simp [usq, and_assoc]
  rw [set_eq]
  refine (h (S0 r) S).trans (ENNReal.ofReal_le_ofReal ?_)
  have pw : S0 r ^ (-((1 : ℝ) / 6)) ≤ 2 * r ^ (-((1 : ℝ) / 120)) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) half (by norm_num)).trans ?_
    have eu : u ^ (-((1 : ℝ) / 6)) = r ^ (-((1 : ℝ) / 120)) := by
      rw [hu, ← Real.rpow_mul r0.le]
      congr 1
      ring
    have two : (2 : ℝ) ^ ((1 : ℝ) / 6) ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le one_le_two (show (1 : ℝ) / 6 ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    rw [Real.div_rpow u0.le zero_le_two, eu, Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left two (Real.rpow_nonneg r0.le _)
  refine (mul_le_mul_of_nonneg_left pw C0.le).trans (le_of_eq ?_)
  ring

end FinalRotors

#print axioms FinalRotors.scaleRange_holds
#print axioms FinalRotors.shiftAtS0_holds
