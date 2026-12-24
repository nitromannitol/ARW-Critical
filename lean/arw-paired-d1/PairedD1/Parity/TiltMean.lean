/-
`TiltMean`: mean, variance and the mean of the logarithm under the tilted offspring law.

The tilted weights are `2^(-x)` times the terms of a negative binomial series with ratio `r < 1/2`,
so the first two moments are again such series. The logarithm is bounded on both sides by
quadratics in `(y - x)/(2x) ≥ -1/2`.
-/
import PairedD1.Parity.Departures
import Mathlib.Analysis.SpecificLimits.Normed

open scoped ENNReal NNReal

namespace ArwPaired

open Parity

private lemma binom_sum (k : ℕ) {r : ℝ} (hr : ‖r‖ < 1) :
    HasSum (fun y : ℕ => ((y + k).choose k : ℝ) * r ^ y) (1 / (1 - r) ^ (k + 1)) :=
  hasSum_choose_mul_geometric_of_norm_lt_one k hr

private lemma choose_shift (k n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * ((n + 1 + k).choose k : ℝ) =
      ((k + 1 : ℕ) : ℝ) * ((n + (k + 1)).choose (k + 1) : ℝ) := by
  have h := Nat.choose_succ_right_eq (n + k + 1) k
  rw [show n + k + 1 - k = n + 1 by omega] at h
  rw [show n + 1 + k = n + k + 1 by omega, show n + (k + 1) = n + k + 1 by omega]
  have h' := congrArg (Nat.cast (R := ℝ)) h
  rw [Nat.cast_mul, Nat.cast_mul] at h'
  linear_combination -h'

private lemma first_sum (k : ℕ) {r : ℝ} (hr : ‖r‖ < 1) :
    HasSum (fun y : ℕ => (y : ℝ) * (((y + k).choose k : ℝ) * r ^ y))
      ((k + 1) * r / (1 - r) ^ (k + 2)) := by
  rw [← hasSum_nat_add_iff' 1]
  have h := (binom_sum (k + 1) hr).mul_left (((k + 1 : ℕ) : ℝ) * r)
  have e : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (((n + 1 + k).choose k : ℝ) * r ^ (n + 1))) =
      fun n : ℕ => ((k + 1 : ℕ) : ℝ) * r * (((n + (k + 1)).choose (k + 1) : ℝ) * r ^ n) := by
    funext n
    rw [← mul_assoc, choose_shift, pow_succ]
    ring
  rw [e, Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have v : (k + 1) * r / (1 - r) ^ (k + 2) =
      ((k + 1 : ℕ) : ℝ) * r * (1 / (1 - r) ^ (k + 1 + 1)) := by
    push_cast
    ring
  rw [v]
  exact h

private lemma second_sum (k : ℕ) {r : ℝ} (hr : ‖r‖ < 1) :
    HasSum (fun y : ℕ => (y : ℝ) * ((y : ℝ) - 1) * (((y + k).choose k : ℝ) * r ^ y))
      ((k + 1) * (k + 2) * r ^ 2 / (1 - r) ^ (k + 3)) := by
  rw [← hasSum_nat_add_iff' 1]
  have h := (first_sum (k + 1) hr).mul_left (((k + 1 : ℕ) : ℝ) * r)
  have e : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) *
        (((n + 1 + k).choose k : ℝ) * r ^ (n + 1))) =
      fun n : ℕ => ((k + 1 : ℕ) : ℝ) * r *
        ((n : ℝ) * (((n + (k + 1)).choose (k + 1) : ℝ) * r ^ n)) := by
    funext n
    have c := choose_shift k n
    have s : ((n + 1 : ℕ) : ℝ) - 1 = n := by
      push_cast
      ring
    rw [s, pow_succ]
    linear_combination ((n : ℝ) * r ^ n * r) * c
  rw [e, Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_mul, sub_zero]
  have v : (k + 1) * (k + 2) * r ^ 2 / (1 - r) ^ (k + 3) =
      ((k + 1 : ℕ) : ℝ) * r * ((((k + 1 : ℕ) : ℝ) + 1) * r / (1 - r) ^ (k + 1 + 2)) := by
    push_cast
    ring
  rw [v]
  exact h

/-- The total weight, the mean and the variance, with `a = (h - 1)/(h + 1)`. -/
private lemma moments (x h : ℕ) (hx : 1 ≤ x) (hh : 1 ≤ h) :
    ∃ S a : ℝ, a = ((h : ℝ) - 1) / ((h : ℝ) + 1) ∧ HasSum (tiltWeight x h) S ∧
      HasSum (fun y : ℕ => (y : ℝ) * tiltWeight x h y) ((x : ℝ) * a * S) ∧
      HasSum (fun y : ℕ => ((y : ℝ) - x * a) ^ 2 * tiltWeight x h y) (x * a * (a + 1) * S) := by
  obtain ⟨m, rfl⟩ : ∃ m, x = m + 1 := ⟨x - 1, by omega⟩
  have hH : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hH0 : (h : ℝ) ≠ 0 := by positivity
  have hH1 : (h : ℝ) + 1 ≠ 0 := by positivity
  set r : ℝ := ((h : ℝ) - 1) / h / 2 with hr
  have hr0 : 0 ≤ r := by
    rw [hr]
    have : (0 : ℝ) ≤ (h : ℝ) - 1 := by linarith
    positivity
  have hr1 : r < 1 := by
    rw [hr, div_div, div_lt_one (by positivity)]
    linarith
  have hrn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have h1r : 1 - r ≠ 0 := by linarith
  have ha : r / (1 - r) = ((h : ℝ) - 1) / ((h : ℝ) + 1) := by
    rw [div_eq_div_iff h1r hH1, hr]
    field_simp
    ring
  have hw : tiltWeight (m + 1) h =
      fun y : ℕ => (1 / 2 : ℝ) ^ (m + 1) * (((y + m).choose m : ℝ) * r ^ y) := by
    funext y
    have hc : (m + 1 + y - 1).choose y = (y + m).choose m := by
      rw [show m + 1 + y - 1 = y + m by omega, Nat.choose_symm_add]
    have hq : ((h : ℝ) - 1) / h = 2 * r := by
      rw [hr]
      ring
    have h2 : (2 : ℝ) ^ y ≠ 0 := by positivity
    unfold tiltWeight offspring
    rw [ite_eq_right (Nat.succ_ne_zero m), hc, hq, mul_pow]
    push_cast
    rw [pow_add, div_pow (1 : ℝ), one_pow]
    field_simp
  set S : ℝ := (1 / 2 : ℝ) ^ (m + 1) * (1 / (1 - r) ^ (m + 1)) with hS
  set a : ℝ := r / (1 - r) with haa
  have h0 : HasSum (tiltWeight (m + 1) h) S := by
    rw [hw]
    exact (binom_sum m hrn).mul_left _
  have h1 : HasSum (fun y : ℕ => (y : ℝ) * tiltWeight (m + 1) h y)
      (((m + 1 : ℕ) : ℝ) * a * S) := by
    have e : (fun y : ℕ => (y : ℝ) * tiltWeight (m + 1) h y) =
        fun y : ℕ => (1 / 2 : ℝ) ^ (m + 1) *
          ((y : ℝ) * (((y + m).choose m : ℝ) * r ^ y)) := by
      funext y
      rw [hw]
      ring
    have v : ((m + 1 : ℕ) : ℝ) * a * S =
        (1 / 2 : ℝ) ^ (m + 1) * ((m + 1) * r / (1 - r) ^ (m + 2)) := by
      rw [haa, hS, pow_succ (1 - r) (m + 1)]
      push_cast
      field_simp
    rw [e, v]
    exact (first_sum m hrn).mul_left _
  have h2 : HasSum (fun y : ℕ => (y : ℝ) * ((y : ℝ) - 1) * tiltWeight (m + 1) h y)
      (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) * a ^ 2 * S) := by
    have e : (fun y : ℕ => (y : ℝ) * ((y : ℝ) - 1) * tiltWeight (m + 1) h y) =
        fun y : ℕ => (1 / 2 : ℝ) ^ (m + 1) *
          ((y : ℝ) * ((y : ℝ) - 1) * (((y + m).choose m : ℝ) * r ^ y)) := by
      funext y
      rw [hw]
      ring
    have v : ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) * a ^ 2 * S =
        (1 / 2 : ℝ) ^ (m + 1) * ((m + 1) * (m + 2) * r ^ 2 / (1 - r) ^ (m + 3)) := by
      rw [haa, hS, pow_add (1 - r) (m + 1) 2, div_pow]
      push_cast
      field_simp
      ring
    rw [e, v]
    exact (second_sum m hrn).mul_left _
  refine ⟨S, a, ha, h0, h1, ?_⟩
  set M : ℝ := ((m + 1 : ℕ) : ℝ) * a with hM
  have e : (fun y : ℕ => ((y : ℝ) - M) ^ 2 * tiltWeight (m + 1) h y) =
      fun y : ℕ => (y : ℝ) * ((y : ℝ) - 1) * tiltWeight (m + 1) h y +
        (1 - 2 * M) * ((y : ℝ) * tiltWeight (m + 1) h y) + M ^ 2 * tiltWeight (m + 1) h y := by
    funext y
    ring
  have v : M * (a + 1) * S =
      ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) * a ^ 2 * S + (1 - 2 * M) * (M * S)
        + M ^ 2 * S := by
    rw [hM]
    ring
  rw [e, v]
  exact (h2.add (h1.mul_left _)).add (h0.mul_left _)

private lemma log_lower {z : ℝ} (hz : -(1 / 2) ≤ z) : z - 2 * z ^ 2 ≤ Real.log (1 + z) := by
  have h1 : 0 < 1 + z := by linarith
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos h1)
  have e : 1 - (1 + z)⁻¹ = z / (1 + z) := by
    field_simp
    ring
  rw [e, le_div_iff₀ h1]
  nlinarith [mul_nonneg (sq_nonneg z) (show (0 : ℝ) ≤ 1 + 2 * z by linarith)]

theorem TiltMean_holds : TiltMean := by
  refine ⟨2, two_pos, fun x h hx hh => ?_⟩
  obtain ⟨S, a, ha, h0, h1, h2⟩ := moments x h hx hh
  have hX : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hH : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hX0 : (x : ℝ) ≠ 0 := by positivity
  have hM : (x : ℝ) * ((h : ℝ) - 1) / ((h : ℝ) + 1) = x * a := by
    rw [ha, mul_div_assoc]
  have hw : ∀ y, 0 ≤ tiltWeight x h y := fun y => by
    have : (0 : ℝ) ≤ (h : ℝ) - 1 := by linarith
    unfold tiltWeight
    positivity
  have ha0 : 0 ≤ a := by
    rw [ha]
    exact div_nonneg (by linarith) (by linarith)
  have ha1 : a ≤ 1 := by
    rw [ha, div_le_one (by linarith)]
    linarith
  have hS0 : 0 ≤ S := h0.nonneg hw
  rw [hM]
  -- the two quadratic bounds of the logarithm
  set z : ℕ → ℝ := fun y => ((y : ℝ) - x) / (2 * x) with hz
  have g1 : HasSum (fun y => tiltWeight x h y * z y) (-((1 - a) / 2) * S) := by
    have e : (fun y => tiltWeight x h y * z y) = fun y : ℕ =>
        (2 * (x : ℝ))⁻¹ * ((y : ℝ) * tiltWeight x h y - x * tiltWeight x h y) := by
      funext y
      simp only [hz]
      ring
    have v : -((1 - a) / 2) * S = (2 * (x : ℝ))⁻¹ * (x * a * S - x * S) := by
      field_simp
      ring
    rw [e, v]
    exact (h1.sub (h0.mul_left _)).mul_left _
  have g2 : HasSum (fun y => tiltWeight x h y * z y ^ 2)
      ((a * (a + 1) / (4 * x) + (1 - a) ^ 2 / 4) * S) := by
    have e : (fun y => tiltWeight x h y * z y ^ 2) = fun y : ℕ =>
        (4 * (x : ℝ) ^ 2)⁻¹ * (((y : ℝ) - x * a) ^ 2 * tiltWeight x h y
          + 2 * (x * a - x) * ((y : ℝ) * tiltWeight x h y - x * a * tiltWeight x h y)
          + (x * a - x) ^ 2 * tiltWeight x h y) := by
      funext y
      simp only [hz]
      ring
    have v : (a * (a + 1) / (4 * x) + (1 - a) ^ 2 / 4) * S =
        (4 * (x : ℝ) ^ 2)⁻¹ * (x * a * (a + 1) * S + 2 * (x * a - x) * (x * a * S - x * a * S)
          + (x * a - x) ^ 2 * S) := by
      field_simp
      ring
    rw [e, v]
    exact ((h2.add ((h1.sub (h0.mul_left _)).mul_left _)).add (h0.mul_left _)).mul_left _
  have hzl : ∀ y, -(1 / 2) ≤ z y := fun y => by
    simp only [hz]
    rw [le_div_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ y := Nat.cast_nonneg y
    linarith
  have hlog : ∀ y : ℕ, Real.log (((x : ℝ) + y) / (2 * x)) = Real.log (1 + z y) := fun y => by
    congr 1
    simp only [hz]
    field_simp
    ring
  have low : ∀ y : ℕ, tiltWeight x h y * z y - 2 * (tiltWeight x h y * z y ^ 2) ≤
      tiltWeight x h y * Real.log (((x : ℝ) + y) / (2 * x)) := fun y => by
    rw [hlog]
    have := mul_le_mul_of_nonneg_left (log_lower (hzl y)) (hw y)
    linarith
  have high : ∀ y : ℕ, tiltWeight x h y * Real.log (((x : ℝ) + y) / (2 * x)) ≤
      tiltWeight x h y * z y := fun y => by
    rw [hlog]
    have h3 : 0 < 1 + z y := by linarith [hzl y]
    have := Real.log_le_sub_one_of_pos h3
    exact mul_le_mul_of_nonneg_left (by linarith) (hw y)
  have glow := g1.sub (g2.mul_left 2)
  have hsum : Summable (fun y : ℕ => tiltWeight x h y * Real.log (((x : ℝ) + y) / (2 * x))) := by
    have d : Summable (fun y : ℕ => tiltWeight x h y * Real.log (((x : ℝ) + y) / (2 * x)) -
        (tiltWeight x h y * z y - 2 * (tiltWeight x h y * z y ^ 2))) := by
      refine Summable.of_nonneg_of_le (fun y => sub_nonneg.2 (low y)) (fun y => ?_)
        (g2.summable.mul_left 2)
      linarith [high y]
    refine (d.add glow.summable).congr fun y => ?_
    ring
  refine ⟨h0.summable, h1.summable, ?_, h2.summable, ?_, hsum, ?_⟩
  · rw [h1.tsum_eq, h0.tsum_eq]
  · rw [h2.tsum_eq, h0.tsum_eq]
    refine mul_le_mul_of_nonneg_right ?_ hS0
    have h4 : a * (a + 1) ≤ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) x)
    linarith
  · rw [h0.tsum_eq]
    refine le_trans ?_ (hasSum_le low glow hsum.hasSum)
    have key : -2 * (1 / (h : ℝ) + 1 / (x : ℝ)) ≤
        -((1 - a) / 2) - 2 * (a * (a + 1) / (4 * x) + (1 - a) ^ 2 / 4) := by
      have hH0 : (0 : ℝ) < h := by linarith
      have hH1 : (0 : ℝ) < (h : ℝ) + 1 := by linarith
      have hb : (1 - a) / 2 = 1 / ((h : ℝ) + 1) := by
        rw [ha]
        field_simp
        ring
      have hb1 : 1 / ((h : ℝ) + 1) ≤ 1 / h := one_div_le_one_div_of_le hH0 (by linarith)
      have hb0 : 0 ≤ 1 / ((h : ℝ) + 1) := by positivity
      have hb2 : 1 / ((h : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
      have hsq : (1 - a) ^ 2 / 4 = (1 / ((h : ℝ) + 1)) ^ 2 := by
        rw [← hb]
        ring
      have hsq2 : (1 / ((h : ℝ) + 1)) ^ 2 ≤ 1 / 2 * (1 / h) := by
        rw [sq]
        exact mul_le_mul hb2 hb1 hb0 (by norm_num)
      have h5 : a * (a + 1) / (4 * x) ≤ 1 / 2 * (1 / x) := by
        rw [div_le_iff₀ (by positivity)]
        have e : 1 / 2 * (1 / (x : ℝ)) * (4 * x) = 2 := by
          field_simp
          ring
        rw [e]
        nlinarith
      have h6 : (0 : ℝ) ≤ 1 / x := by positivity
      rw [hsq, hb]
      linarith
    have := mul_le_mul_of_nonneg_right key hS0
    linarith

end ArwPaired
