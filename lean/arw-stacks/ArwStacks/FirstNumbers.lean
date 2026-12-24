/-
The choice of the scale `K = 2 ^ κ`: for every dimension `d ≥ 1` and all positive constants
there is `κ ≥ 3` such that the weighted sum of exponentials over the dyadic scales stays
below one, uniformly in the number of scales.
-/
import ArwStacks.FirstCut
import ArwStacks.KappaLine

open MeasureTheory Filter Matrix
open ArwMonotonicity ArwDensity
open scoped ENNReal Topology Classical

namespace ArwStacks

namespace Fi

namespace FirstNumbers

/-- The partial sums of the geometric series `2 * (1/4)^(j+1)` in closed form. -/
lemma geom_sum_quarter (J : ℕ) :
    ∑ j ∈ Finset.range J, 2 * (1 / 4 : ℝ) ^ (j + 1) = 2 / 3 * (1 - (1 / 4 : ℝ) ^ J) := by
  induction J with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- If the coefficient `B` is at most `-3`, the term at scale `j` is at most `(1/4)^(j+1)`. -/
lemma exp_term_le {B : ℝ} (hB : B ≤ -3) {d : ℕ} (hd : d ≠ 0) (j : ℕ) :
    Real.exp (B * ((2 : ℝ) ^ j) ^ d) ≤ (1 / 4 : ℝ) ^ (j + 1) := by
  -- The number `(2^j)^d` is at least `j + 1`.
  have h0 : ((j : ℝ) + 1) ≤ (2 : ℝ) ^ j := by exact_mod_cast j.lt_two_pow_self
  have h1 : ((j : ℝ) + 1) ≤ ((2 : ℝ) ^ j) ^ d :=
    h0.trans (le_self_pow₀ (one_le_pow₀ (by norm_num)) hd)
  have hy : (0 : ℝ) ≤ ((2 : ℝ) ^ j) ^ d := by positivity
  have h2 : B * ((2 : ℝ) ^ j) ^ d ≤ ((j + 1 : ℕ) : ℝ) * (-3) := by
    have := mul_le_mul_of_nonneg_right hB hy
    push_cast
    nlinarith
  -- The number `exp (-3)` is at most `1/4`.
  have h3 : Real.exp (-3) ≤ 1 / 4 := by
    rw [Real.exp_neg, inv_eq_one_div]
    have := Real.add_one_le_exp 3
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  calc Real.exp (B * ((2 : ℝ) ^ j) ^ d) ≤ Real.exp (((j + 1 : ℕ) : ℝ) * (-3)) :=
        Real.exp_le_exp.2 h2
    _ = Real.exp (-3) ^ (j + 1) := Real.exp_nat_mul _ _
    _ ≤ (1 / 4 : ℝ) ^ (j + 1) := pow_le_pow_left₀ (Real.exp_pos _).le h3 _

/-- One can choose `κ ≥ 3` such that the coefficient in the exponent is at most `-3`:
the term `p (2^κ/4)^d / 4` grows at least like `4^κ`, while the logarithmic term grows
only linearly in `κ`. -/
lemma exists_kappa (d : ℕ) (hd : 1 ≤ d) (C4 ε p : ℝ) (hC4 : 0 < C4) (hε : 0 < ε)
    (hε1 : ε < 1) (hp : 0 < p) : ∃ κ : ℕ, 3 ≤ κ ∧
      C4 * (1 + Real.log ((2 : ℝ) ^ κ / ε)) - p * ((2 : ℝ) ^ κ / 4) ^ d / 4 ≤ -3 := by
  by_cases h1 : d = 1
  · subst h1
    exact KappaLine_holds C4 ε p hC4 hε hε1 hp
  have hd2 : 2 ≤ d := by omega
  have hlogε : Real.log ε < 0 := Real.log_neg hε hε1
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = 3 + C4 * (3 - Real.log ε) := ⟨_, rfl⟩
  have hA : 0 < A := by
    have : 0 < C4 * (3 - Real.log ε) := mul_pos hC4 (by linarith)
    linarith
  obtain ⟨n, hn⟩ := exists_nat_ge (4 * (A + C4) / p)
  refine ⟨max n 1 + 2, by omega, ?_⟩
  set m := max n 1 with hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_max_right n 1
  have hmn : 4 * (A + C4) / p ≤ m := hn.trans (by exact_mod_cast le_max_left n 1)
  have hk : 4 * (A + C4) ≤ m * p := (div_le_iff₀ hp).1 hmn
  have hx : (2 : ℝ) ^ (m + 2) / 4 = 2 ^ m := by rw [pow_add]; norm_num
  have hxm : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast m.lt_two_pow_self.le
  have hxd : (2 : ℝ) ^ m * 2 ^ m ≤ ((2 : ℝ) ^ m) ^ d := by
    rw [← pow_two]
    exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hd2
  have hlog : Real.log ((2 : ℝ) ^ (m + 2) / ε) = ((m : ℝ) + 2) * Real.log 2 - Real.log ε := by
    rw [Real.log_div (by positivity) hε.ne', Real.log_pow]
    push_cast
    ring
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    linarith
  rw [hx, hlog]
  have e1 : (m : ℝ) * m ≤ 2 ^ m * 2 ^ m := mul_le_mul hxm hxm (Nat.cast_nonneg _) (by positivity)
  have e2 : p * ((m : ℝ) * m) ≤ p * ((2 : ℝ) ^ m) ^ d :=
    mul_le_mul_of_nonneg_left (e1.trans hxd) hp.le
  have e3 : 4 * (A + C4) * m ≤ m * p * m := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)
  have e4 : C4 * (((m : ℝ) + 2) * Real.log 2) ≤ C4 * ((m : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hl2.le) hC4.le
  have e5 : A ≤ A * m := le_mul_of_one_le_right hA.le hm1
  linarith

end FirstNumbers

open FirstNumbers in
/-- The choice of `K = 2 ^ κ`: the scale `κ` can be fixed, independently of the number of
scales `J`, so that the sum of the exponential terms is less than one. -/
theorem Numbers_of : Numbers := by
  intro d hd C4 ε p hC4 hε hε1 hp
  obtain ⟨κ, hκ, hB⟩ := exists_kappa d hd C4 ε p hC4 hε hε1 hp
  refine ⟨κ, hκ, fun J => ?_⟩
  calc _ ≤ ∑ j ∈ Finset.range J, 2 * (1 / 4 : ℝ) ^ (j + 1) :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (exp_term_le hB (by omega) j) (by norm_num)
    _ < 1 := by
        rw [geom_sum_quarter]
        have : 0 ≤ (1 / 4 : ℝ) ^ J := by positivity
        linarith

end Fi

end ArwStacks
