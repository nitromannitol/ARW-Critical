import StoredChipsThreshold.StageMeasurability

/-!
The comparisons of constants in the proof of the proposition on large jump counts,
for `k ≥ C g m^d`.
-/

namespace HeightStacks.Threshold.LargeJumps

/-- `n` exponentially small terms multiply to a bounded factor. -/
lemma one_add_pow_le {C x : ℝ} {n : ℕ} (hC : 0 ≤ C) (hx : 0 ≤ x) (hn : n * x ≤ 1) :
    (1 + C * x) ^ n ≤ Real.exp C := by
  have h1 : 1 + C * x ≤ Real.exp (C * x) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (by positivity) h1 n).trans ?_
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  calc (n : ℝ) * (C * x) = C * (n * x) := by ring
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hn hC
    _ = C := mul_one C

/-- `m^d exp (-c k / 16) ≤ 1`. -/
lemma card_mul_exp_le_one {c g k C : ℝ} {n : ℕ} (hc : 0 < c) (hg : Real.log 2 ≤ g)
    (hC : 16 / (c * Real.log 2) ≤ C) (hk : C * (g * n) ≤ k) :
    n * Real.exp (-(c * k / 16)) ≤ 1 := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hg0 : 0 < g := hl.trans_le hg
  have h1 : 16 ≤ C * (c * Real.log 2) := (div_le_iff₀ (mul_pos hc hl)).1 hC
  have hC0 : 0 ≤ C := le_trans (div_nonneg (by norm_num) (mul_pos hc hl).le) hC
  have h2 : 16 * (n : ℝ) ≤ c * k := by
    have h3 : C * (c * Real.log 2) * n ≤ C * (c * g) * n := by gcongr
    calc 16 * (n : ℝ) ≤ C * (c * Real.log 2) * n :=
          mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      _ ≤ C * (c * g) * n := h3
      _ = c * (C * (g * n)) := by ring
      _ ≤ c * k := mul_le_mul_of_nonneg_left hk hc.le
  have h4 : Real.exp (-(c * k / 16)) ≤ Real.exp (-(n : ℝ)) := Real.exp_le_exp.2 (by linarith)
  refine (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)).trans ?_
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (n : ℝ)]

/-- `a^(m^d) exp (-c (k / 4) / g) ≤ 1`. -/
lemma pow_mul_exp_le_one {c g k C : ℝ} {a n : ℕ} (hc : 0 < c) (hg : 0 < g) (ha : 1 ≤ a)
    (hC : 4 * Real.log a / c ≤ C) (hk : C * (g * n) ≤ k) :
    (a : ℝ) ^ n * Real.exp (-(c * (k / 4) / g)) ≤ 1 := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have h1 : 4 * Real.log a ≤ C * c := (div_le_iff₀ hc).1 hC
  have h2 : (n : ℝ) * Real.log a ≤ c * (k / 4) / g := by
    rw [le_div_iff₀ hg]
    have h3 : 4 * Real.log a * (g * n) ≤ C * c * (g * n) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h4 : c * (C * (g * n)) ≤ c * k := mul_le_mul_of_nonneg_left hk hc.le
    nlinarith
  have h5 : (a : ℝ) ^ n = Real.exp (n * Real.log a) := by
    rw [Real.exp_nat_mul, Real.exp_log ha0]
  rw [h5, ← Real.exp_add, Real.exp_le_one_iff]
  linarith

end HeightStacks.Threshold.LargeJumps
