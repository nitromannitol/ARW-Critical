/-
The sum over the scales `2^j R0` of a polynomial times an exponential decays exponentially in `R0`.
-/
import Spread.Pieces

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped NNReal ENNReal Classical

namespace ArwSpread

/-- The polynomial factor is absorbed by half of the exponential. -/
private lemma poly_exp (d K : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ((2 * (K * n) + 1 : ℕ) : ℝ) ^ d ≤ C * Real.exp (c / 2 * n) := by
  refine ⟨(2 * K + 1 : ℝ) ^ d * d.factorial / (c / 2) ^ d * Real.exp (c / 2), by positivity,
    fun n => ?_⟩
  have h1 : ((2 * (K * n) + 1 : ℕ) : ℝ) ≤ (2 * K + 1 : ℝ) * (n + 1) := by
    push_cast
    nlinarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h2 : ((n : ℝ) + 1) ^ d
      ≤ d.factorial / (c / 2) ^ d * Real.exp (c / 2 * (n + 1)) := by
    have h := Real.pow_div_factorial_le_exp (c / 2 * (n + 1)) (by positivity) d
    rw [mul_pow, div_le_iff₀ (by positivity)] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have h3 : Real.exp (c / 2 * (n + 1)) = Real.exp (c / 2) * Real.exp (c / 2 * n) := by
    rw [← Real.exp_add]
    ring_nf
  calc ((2 * (K * n) + 1 : ℕ) : ℝ) ^ d
      ≤ ((2 * K + 1 : ℝ) * (n + 1)) ^ d := pow_le_pow_left₀ (by positivity) h1 d
    _ = (2 * K + 1 : ℝ) ^ d * ((n : ℝ) + 1) ^ d := mul_pow _ _ _
    _ ≤ (2 * K + 1 : ℝ) ^ d
          * (d.factorial / (c / 2) ^ d * Real.exp (c / 2 * (n + 1))) := by gcongr
    _ = _ := by
        rw [h3]
        ring

theorem ScaleSum_holds : ScaleSum := by
  intro d K c hc
  obtain ⟨C, hC, hpoly⟩ := poly_exp d K hc
  set q := Real.exp (-(c / 2)) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  refine ⟨C / (1 - q), c / 2, by positivity, fun R0 hR0 => ?_⟩
  set f : ℕ → ℝ := fun j => ((2 * (K * (2 ^ j * R0)) + 1 : ℕ) : ℝ) ^ d
    * Real.exp (-c * ((2 ^ j * R0 : ℕ) : ℝ)) with hf
  set g : ℕ → ℝ := fun j => C * Real.exp (-(c / 2) * (R0 : ℝ)) * q ^ j with hg
  have hfg : ∀ j, f j ≤ g j := by
    intro j
    have hn : R0 + j ≤ 2 ^ j * R0 := by
      have h1 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
      have h2 : (j + 1) * R0 ≤ 2 ^ j * R0 := Nat.mul_le_mul_right _ h1
      have h3 : j ≤ j * R0 := Nat.le_mul_of_pos_right _ hR0
      rw [add_one_mul] at h2
      omega
    have hnr : (R0 : ℝ) + j ≤ ((2 ^ j * R0 : ℕ) : ℝ) := by exact_mod_cast hn
    calc f j ≤ C * Real.exp (c / 2 * ((2 ^ j * R0 : ℕ) : ℝ))
            * Real.exp (-c * ((2 ^ j * R0 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (hpoly _) (Real.exp_pos _).le
      _ = C * Real.exp (-(c / 2) * ((2 ^ j * R0 : ℕ) : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
      _ ≤ C * Real.exp (-(c / 2) * ((R0 : ℝ) + j)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
          exact mul_le_mul_of_nonpos_left hnr (by linarith)
      _ = g j := by
          simp only [hg, hq]
          rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
          ring_nf
  have hg_sum : Summable g := (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hf_sum : Summable f :=
    Summable.of_nonneg_of_le (fun j => by positivity) hfg hg_sum
  refine ⟨hf_sum, (hf_sum.tsum_le_tsum hfg hg_sum).trans_eq ?_⟩
  simp only [hg]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  ring

end ArwSpread
