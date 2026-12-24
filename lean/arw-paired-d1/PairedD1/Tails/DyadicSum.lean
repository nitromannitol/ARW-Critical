/-
`DyadicSum` (l.700 of paired.tex, 354946d6395c): from `k n / n → ρ` and the doubling
bound, `|k n - ρ n| ≤ K' n ^ b log (2 n)`. Sum the differences of `k m / m` over `m = 2 ^ j n`.
-/
import PairedD1.Tails.Statements

open Filter
open scoped Topology

namespace ArwPaired

theorem DyadicSum_holds : DyadicSum := by
  intro ρ b K k hb hK hlim hdbl
  set q : ℝ := (2 : ℝ) ^ (b - 1) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hsum : Summable (fun j : ℕ => ((j : ℝ) + 1) * q ^ j) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖q‖ < 1 by rwa [Real.norm_of_nonneg hq0.le])
    have h2 := summable_geometric_of_lt_one hq0.le hq1
    refine (h1.add h2).congr fun j => ?_
    simp only [pow_one]; ring
  set S := ∑' j : ℕ, ((j : ℝ) + 1) * q ^ j with hSdef
  have hS : 0 < S := hsum.tsum_pos (fun j => by positivity) 0 (by simp)
  refine ⟨K * S, by positivity, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : 0 < Real.log (2 * n) := Real.log_pos (by linarith)
  set f : ℕ → ℝ := fun j => k (2 ^ j * n) / ((2 ^ j * n : ℕ) : ℝ) with hf
  set D : ℝ := K * (n : ℝ) ^ (b - 1) * Real.log (2 * n) with hD
  have step : ∀ j : ℕ, dist (f j) (f j.succ) ≤ D * (((j : ℝ) + 1) * q ^ j) := by
    intro j
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 2 ^ j * n := ⟨_, rfl⟩
    have hm1 : 1 ≤ m := by rw [hm]; exact Nat.mul_pos (pow_pos two_pos j) hn
    have e : 2 ^ j.succ * n = 2 * m := by rw [hm, Nat.succ_eq_add_one, pow_succ]; ring
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hmR : (m : ℝ) = (2 : ℝ) ^ j * n := by rw [hm]; push_cast; ring
    have hfj : f j = k m / (m : ℝ) := by simp only [hf, ← hm]
    have hfs : f j.succ = k (2 * m) / ((2 * m : ℕ) : ℝ) := by simp only [hf, e]
    have h3 : k (2 * m) / ((2 * m : ℕ) : ℝ) - k m / (m : ℝ) = (k (2 * m) - 2 * k m) / (2 * m) := by
      push_cast; field_simp
    rw [hfj, hfs, Real.dist_eq, abs_sub_comm, h3, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * m), div_le_iff₀ (by positivity)]
    refine (hdbl m hm1).trans ?_
    have e1 : (m : ℝ) ^ b = (n : ℝ) ^ (b - 1) * q ^ j * m := by
      have h4 : (m : ℝ) ^ (b - 1) = (n : ℝ) ^ (b - 1) * q ^ j := by
        rw [hmR, Real.mul_rpow (by positivity) hn0.le, hq,
          ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (j : ℝ),
          Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      rw [← h4, ← Real.rpow_add_one hm0.ne', sub_add_cancel]
    have e2 : Real.log (2 * m) ≤ ((j : ℝ) + 1) * Real.log (2 * n) := by
      have h5 : (2 : ℝ) * m = 2 ^ j * (2 * n) := by rw [hmR]; ring
      rw [h5, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have h6 : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log two_pos (by linarith)
      have := mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
      linarith
    rw [e1]
    have h7 : 0 ≤ K * ((n : ℝ) ^ (b - 1) * q ^ j * m) := by positivity
    have h8 : 0 ≤ K * ((n : ℝ) ^ (b - 1) * q ^ j * m) * (((j : ℝ) + 1) * Real.log (2 * n)) := by
      positivity
    calc K * ((n : ℝ) ^ (b - 1) * q ^ j * m) * Real.log (2 * m)
        ≤ K * ((n : ℝ) ^ (b - 1) * q ^ j * m) * (((j : ℝ) + 1) * Real.log (2 * n)) :=
          mul_le_mul_of_nonneg_left e2 h7
      _ ≤ D * (((j : ℝ) + 1) * q ^ j) * (2 * m) := by rw [hD]; linarith
  have htend : Tendsto f atTop (𝓝 ρ) := by
    have h : Tendsto (fun j : ℕ => 2 ^ j * n) atTop atTop :=
      tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_right _ hn)
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    exact hlim.comp h
  have h9 := dist_le_tsum_of_dist_le_of_tendsto₀ _ step (hsum.mul_left D) htend
  have h10 : f 0 = k n / n := by simp [hf]
  rw [tsum_mul_left, ← hSdef, h10, Real.dist_eq] at h9
  have h11 : k n - ρ * n = (k n / n - ρ) * n := by field_simp
  have h12 : (n : ℝ) ^ b = (n : ℝ) ^ (b - 1) * n := by
    rw [← Real.rpow_add_one hn0.ne', sub_add_cancel]
  rw [h11, abs_mul, abs_of_pos hn0, h12]
  refine (mul_le_mul_of_nonneg_right h9 hn0.le).trans_eq ?_
  rw [hD]; ring

end ArwPaired

#print axioms ArwPaired.DyadicSum_holds
