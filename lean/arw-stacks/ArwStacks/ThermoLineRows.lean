/-
Dimension one: the numbers.
-/
import ArwStacks.ThermoDetRatioLine

open ArwMonotonicity ArwDensity
open scoped ENNReal Classical

namespace ArwStacks

namespace Th

theorem RateLine_holds : RateLine := by
  intro δ hδ _
  set K : ℝ := 24 / δ with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨s0, hs0⟩ :=
    exists_nat_ge (max (max 1 (8 / δ)) (8 * (Real.log 16 + 3 * Real.log K) / δ))
  have hs01 : (1 : ℝ) ≤ s0 := ((le_max_left _ _).trans (le_max_left _ _)).trans hs0
  have hs01' : 1 ≤ s0 := by exact_mod_cast hs01
  refine ⟨s0 ^ 2, Nat.one_le_pow _ _ hs01', fun r hr => ?_⟩
  set s := Nat.sqrt r with hs
  have hss : s0 ≤ s := by rw [hs]; exact Nat.le_sqrt'.2 hr
  have hsR : (s0 : ℝ) ≤ s := by exact_mod_cast hss
  have hs1 : (1 : ℝ) ≤ s := hs01.trans hsR
  have hr1 : 1 ≤ r := (Nat.one_le_pow _ _ hs01').trans hr
  have hs8 : 8 ≤ (s : ℝ) * δ :=
    (div_le_iff₀ hδ).1 ((((le_max_right _ _).trans (le_max_left _ _)).trans hs0).trans hsR)
  have hslog : 8 * (Real.log 16 + 3 * Real.log K) ≤ (s : ℝ) * δ :=
    (div_le_iff₀ hδ).1 (((le_max_right _ _).trans hs0).trans hsR)
  set R := bigSide 1 r with hR
  have hRs : R = r * s := bigSide_one r
  have hsle : s ≤ R := by rw [hRs]; exact Nat.le_mul_of_pos_left s hr1
  have hR3 : (R : ℝ) ≤ 3 * (s : ℝ) ^ 3 := by
    have h1 : r ≤ s * s + s + s := Nat.sqrt_le_add r
    have h2 : (r : ℝ) ≤ s * s + s + s := by exact_mod_cast h1
    have h3 : (r : ℝ) ≤ 3 * (s : ℝ) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hs1 (zero_le_one.trans hs1)]
    have h4 := mul_le_mul_of_nonneg_right h3 (zero_le_one.trans hs1)
    rw [hRs, Nat.cast_mul]
    exact h4.trans_eq (by ring)
  -- the logarithm of the loss is smaller than the gain
  have hlog : Real.log (4 * ((R : ℝ) + 1)) + 1 ≤ (s : ℝ) * δ / 4 := by
    have hs0' : (0 : ℝ) < s := zero_lt_one.trans_le hs1
    have h1 : 4 * ((R : ℝ) + 1) ≤ 16 * (s : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ (s : ℝ) ^ 3 := one_le_pow₀ hs1
      linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (show (16 : ℝ) ≠ 0 by norm_num) (pow_ne_zero 3 hs0'.ne'), Real.log_pow,
      Nat.cast_ofNat] at h2
    have h3 := Real.log_le_sub_one_of_pos (div_pos hs0' hK0)
    rw [Real.log_div hs0'.ne' hK0.ne'] at h3
    have h4 : (s : ℝ) / K = s * δ / 24 := by rw [hK, div_div_eq_mul_div]
    linarith
  refine ⟨1 / (4 * ((R : ℝ) + 1)), by positivity,
    max (max ⌈8 * (R : ℝ) / δ⌉₊ (2 * (R + 1))) (4 * (R + 1) * R), fun n hn => ?_⟩
  have hn1 : 8 * (R : ℝ) ≤ (n : ℝ) * δ :=
    (div_le_iff₀ hδ).1 ((Nat.le_ceil _).trans
      (by exact_mod_cast ((le_max_left _ _).trans (le_max_left _ _)).trans hn))
  have hn2 : 2 * ((R : ℝ) + 1) ≤ n := by
    exact_mod_cast ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn3 : 4 * ((R : ℝ) + 1) * R ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  dsimp only
  rw [manyCount_one, ← hs]
  set m := n / (R + 1) with hm
  have hR1 : (0 : ℝ) < (R : ℝ) + 1 := by positivity
  have hdiv : n < m * (R + 1) + (R + 1) := Nat.lt_div_mul_add (Nat.succ_pos R)
  have hdivR : (n : ℝ) < m * ((R : ℝ) + 1) + ((R : ℝ) + 1) := by exact_mod_cast hdiv
  constructor
  · have h1 : (m : ℝ) * ((R : ℝ) + 1) ≤ n := by exact_mod_cast Nat.div_mul_le_self n (R + 1)
    have h2 : 8 ≤ ((R : ℝ) + 1) * δ := by
      have h3 : (s : ℝ) ≤ (R : ℝ) + 1 := by exact_mod_cast hsle.trans (Nat.le_succ R)
      exact hs8.trans (mul_le_mul_of_nonneg_right h3 hδ.le)
    have h4 : (m : ℝ) * 8 ≤ (n : ℝ) * δ := by
      refine (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 hδ.le
    rw [Nat.cast_add]
    linarith
  · have hk : n - m * (R + 1) ≤ R := by omega
    have hkR : ((n - m * (R + 1) : ℕ) : ℝ) ≤ R := by exact_mod_cast hk
    set k := n - m * (R + 1)
    set N := ⌈δ / 4 * (m : ℝ)⌉₊
    have hN : δ / 4 * (m : ℝ) ≤ N := Nat.le_ceil _
    have h2m : (2 : ℝ≥0∞) ^ m = ENNReal.ofReal ((2 : ℝ) ^ m) := by
      rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, h2m, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hA : (0 : ℝ) < 2 * ((R : ℝ) + 1) := by positivity
    have e1 : (2 * ((R : ℝ) + 1)) ^ m = Real.exp (m * Real.log (2 * ((R : ℝ) + 1))) := by
      rw [Real.exp_nat_mul, Real.exp_log hA]
    have e2 : ∀ j : ℕ, (2 : ℝ) ^ j = Real.exp (j * Real.log 2) := fun j => by
      rw [Real.exp_nat_mul, Real.exp_log two_pos]
    rw [e1, e2 k, e2 m, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hL : Real.log (2 * ((R : ℝ) + 1)) + Real.log 2 = Real.log (4 * ((R : ℝ) + 1)) := by
      rw [← Real.log_mul hA.ne' two_ne_zero]
      congr 1
      ring
    have h2 : (k : ℝ) * Real.log 2 ≤ R := by
      have h := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
      exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith)).trans hkR
    have h3 : (m : ℝ) * (Real.log (4 * ((R : ℝ) + 1)) + 1) ≤ N * s := by
      refine (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m)).trans ?_
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg s))
      ring
    have h4 : -(m : ℝ) + R ≤ -(1 / (4 * ((R : ℝ) + 1))) * n := by
      rw [neg_mul, one_div_mul_eq_div, le_neg, div_le_iff₀ (by positivity)]
      linarith
    rw [← hL] at h3
    linarith

end Th

end ArwStacks
