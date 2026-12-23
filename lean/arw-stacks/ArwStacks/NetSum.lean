/-
The sum over the dyadic scales of the logarithm of the number of records: every term is at most a
constant times `(R / ℓ) ^ d` times `2 ^ (-i) (a + i b)`, and this series converges.
-/
import ArwStacks.PotentialNetCut

open ArwMonotonicity ArwDensity

namespace ArwStacks

open PotentialNetCut

/-- The sum over the dyadic scales. -/
theorem NetSum_of : NetSum := by
  intro d hd A hA
  set a : ℝ := Real.log (2 * A + 1) with ha
  set b : ℝ := Real.log 4 with hb
  have ha0 : 0 ≤ a := Real.log_nonneg (by linarith)
  have hb0 : 0 ≤ b := Real.log_nonneg (by norm_num)
  refine ⟨35 ^ d * (2 * a + 2 * b + 1), by positivity, fun R ℓ n hℓ hn => ?_⟩
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  set Q : ℝ := (R : ℝ) / ℓ with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hterm : ∀ i ∈ Finset.range (n + 1),
      ((R : ℝ) / (ℓ * 2 ^ i) + 17) ^ d * Real.log (2 * A * 4 ^ i + 1)
        ≤ 35 ^ d * Q ^ d * (a * (1 / 2) ^ i + b * (i * (1 / 2) ^ i)) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h2 : (0 : ℝ) < 2 ^ i := by positivity
    have hsc : ℓ * 2 ^ i ≤ 2 * R :=
      (Nat.mul_le_mul_left ℓ (Nat.pow_le_pow_right (by norm_num) hi')).trans hn
    have hsc' : (ℓ : ℝ) * 2 ^ i ≤ 2 * R := by exact_mod_cast hsc
    have hhalf : (1 : ℝ) / 2 ≤ R / (ℓ * 2 ^ i) := by
      rw [le_div_iff₀ (mul_pos hℓ0 h2)]; linarith
    have hbase : (R : ℝ) / (ℓ * 2 ^ i) + 17 ≤ 35 * Q * (1 / 2) ^ i := by
      have e : 35 * Q * (1 / 2 : ℝ) ^ i = 35 * ((R : ℝ) / (ℓ * 2 ^ i)) := by
        rw [hQ, div_pow, one_pow]; field_simp
      rw [e]; linarith
    have hpow : ((R : ℝ) / (ℓ * 2 ^ i) + 17) ^ d ≤ 35 ^ d * Q ^ d * (1 / 2) ^ i := by
      refine (pow_le_pow_left₀ (by positivity) hbase d).trans ?_
      rw [mul_pow, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact pow_le_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
        (by omega)
    have h4 : (1 : ℝ) ≤ 4 ^ i := one_le_pow₀ (by norm_num)
    have hlog : Real.log (2 * A * 4 ^ i + 1) ≤ a + i * b := by
      have h1 : Real.log (2 * A * 4 ^ i + 1) ≤ Real.log ((2 * A + 1) * 4 ^ i) :=
        Real.log_le_log (by positivity) (by nlinarith)
      rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    have hlog0 : 0 ≤ Real.log (2 * A * 4 ^ i + 1) :=
      Real.log_nonneg (le_add_of_nonneg_left (by positivity))
    refine (mul_le_mul hpow hlog hlog0 (by positivity)).trans_eq ?_
    ring
  have hr : ‖(1 / 2 : ℝ)‖ < 1 := by rw [Real.norm_eq_abs]; norm_num [abs_lt]
  have hg : ∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ i ≤ 2 := sum_geometric_two_le _
  have hs : Summable fun i : ℕ => (i : ℝ) * (1 / 2 : ℝ) ^ i :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable
  have hm : ∑ i ∈ Finset.range (n + 1), (i : ℝ) * (1 / 2) ^ i ≤ 2 := by
    refine (hs.sum_le_tsum _ fun i _ => by positivity).trans_eq ?_
    rw [tsum_coe_mul_geometric_of_norm_lt_one hr]
    norm_num
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    mul_right_comm (35 ^ d : ℝ) (2 * a + 2 * b + 1)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 := mul_le_mul_of_nonneg_left hg ha0
  have h2 := mul_le_mul_of_nonneg_left hm hb0
  linarith

end ArwStacks
