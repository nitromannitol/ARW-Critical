/-
Two series estimates for `e:local`: a polynomial times a stretched exponential, and the sum of a
stretched exponential over the dyadic scales.
-/
import Mathlib

namespace ArwLocalization.Local

lemma pow_le_exp (n : ℕ) {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 1 ≤ R →
      R ^ n * Real.exp (-c * R ^ β) ≤ K * Real.exp (-(c / 2) * R ^ β) := by
  set m := ⌈(n : ℝ) / β⌉₊ with hm
  refine ⟨m.factorial * (2 / c) ^ m, by positivity, fun R hR => ?_⟩
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have h1 : R ^ n ≤ (R ^ β) ^ m := by
    rw [← Real.rpow_natCast R n, ← Real.rpow_natCast (R ^ β) m, ← Real.rpow_mul hR0]
    refine Real.rpow_le_rpow_of_exponent_le hR ?_
    have h := Nat.le_ceil ((n : ℝ) / β)
    rw [← hm, div_le_iff₀ hβ] at h
    linarith
  have h2 : (R ^ β) ^ m ≤ m.factorial * (2 / c) ^ m * Real.exp (c / 2 * R ^ β) := by
    have h := Real.pow_div_factorial_le_exp (c / 2 * R ^ β)
      (mul_nonneg (by positivity) (Real.rpow_nonneg hR0 _)) m
    rw [div_le_iff₀ (by positivity)] at h
    have e : (R ^ β) ^ m = (2 / c) ^ m * (c / 2 * R ^ β) ^ m := by
      rw [← mul_pow]
      congr 1
      field_simp
    rw [e]
    calc (2 / c) ^ m * (c / 2 * R ^ β) ^ m
        ≤ (2 / c) ^ m * (Real.exp (c / 2 * R ^ β) * m.factorial) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  calc R ^ n * Real.exp (-c * R ^ β)
      ≤ m.factorial * (2 / c) ^ m * Real.exp (c / 2 * R ^ β) * Real.exp (-c * R ^ β) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
    _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf

/-- The sum over the dyadic scales. -/
lemma dyadic_sum {C c β : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hβ : 0 < β) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℕ, 1 ≤ R → ∀ n : ℕ,
      ∑ j ∈ Finset.range n, C * Real.exp (-c * ((2 ^ j * R : ℕ) : ℝ) ^ β)
        ≤ K * Real.exp (-c * (R : ℝ) ^ β) := by
  set b : ℝ := 2 ^ β with hb
  have hb1 : 1 < b := Real.one_lt_rpow one_lt_two hβ
  set r := Real.exp (-c * (b - 1)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  refine ⟨C * (1 - r)⁻¹, mul_nonneg hC (inv_nonneg.2 (by linarith)), fun R hR n => ?_⟩
  have hR1 : (1 : ℝ) ≤ (R : ℝ) ^ β := Real.one_le_rpow (by exact_mod_cast hR) hβ.le
  have hterm : ∀ j : ℕ, C * Real.exp (-c * ((2 ^ j * R : ℕ) : ℝ) ^ β)
      ≤ C * Real.exp (-c * (R : ℝ) ^ β) * r ^ j := by
    intro j
    have e : ((2 ^ j * R : ℕ) : ℝ) ^ β = b ^ j * (R : ℝ) ^ β := by
      push_cast
      rw [Real.mul_rpow (by positivity) (by positivity), hb, ← Real.rpow_natCast 2 j,
        ← Real.rpow_natCast (2 ^ β) j, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_mul zero_le_two, mul_comm (j : ℝ)]
    have hB : 1 + (j : ℝ) * (b - 1) ≤ b ^ j := by
      have h := one_add_mul_le_pow (a := b - 1) (by linarith) j
      rwa [add_sub_cancel] at h
    have hX : 1 ≤ b ^ j := one_le_pow₀ hb1.le
    rw [mul_assoc, e, hr, ← Real.exp_nat_mul, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
    have h2 : b ^ j - 1 ≤ (b ^ j - 1) * (R : ℝ) ^ β :=
      le_mul_of_one_le_right (by linarith) hR1
    nlinarith [mul_le_mul_of_nonneg_left (show (j : ℝ) * (b - 1) ≤ (b ^ j - 1) * (R : ℝ) ^ β by
      linarith) hc.le]
  calc ∑ j ∈ Finset.range n, C * Real.exp (-c * ((2 ^ j * R : ℕ) : ℝ) ^ β)
      ≤ ∑ j ∈ Finset.range n, C * Real.exp (-c * (R : ℝ) ^ β) * r ^ j :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = C * Real.exp (-c * (R : ℝ) ^ β) * ∑ j ∈ Finset.range n, r ^ j := by rw [Finset.mul_sum]
    _ ≤ C * Real.exp (-c * (R : ℝ) ^ β) * (1 - r)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC (Real.exp_pos _).le)
        rw [← tsum_geometric_of_lt_one hr0 hr1]
        exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun j _ => pow_nonneg hr0 j
    _ = _ := by ring

end ArwLocalization.Local
