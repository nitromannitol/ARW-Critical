/-
The series `∑_{m ≥ 1} C(2m, m) 4^(-m) / (2m)` has sum `log 2`; here we prove that all its partial
sums are at most `log 2`. The proof integrates the logarithmic series against the Wallis integrals
of `cos^(2m)` over `[0, π]` and uses the known value of the integral of `log sin`.
Lines of the text: l.243 of driven.tex.
-/
import HighDim.Strict.Pieces
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim.Strict

/-- Wallis: the integral of `cos^(2m)` over `[0, π]` is `π C(2m, m) 4^(-m)`. -/
private lemma wallis (m : ℕ) :
    ∫ x in (0 : ℝ)..Real.pi, Real.cos x ^ (2 * m) = Real.pi * LoopAux.ub m := by
  induction m with
  | zero => simp [LoopAux.ub]
  | succ m ih =>
    have h2 : (0 : ℝ) < 2 * m + 2 := by positivity
    have h' : LoopAux.ub (m + 1) = LoopAux.ub m * (2 * m + 1) / (2 * m + 2) := by
      rw [eq_div_iff h2.ne']; exact LoopAux.ub_succ m
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, integral_cos_pow, ih, h']
    simp only [Real.sin_pi, Real.sin_zero, mul_zero, sub_self, zero_div, zero_add]
    push_cast
    ring

/-- For `0 < x < π`, with `t = cos² x < 1`, the partial sums of `∑ t^m / (2m)` are at most
`-(1/2) log (1 - t) = -log (sin x)`. -/
private lemma point {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) (N : ℕ) :
    ∑ k ∈ Finset.range N, Real.cos x ^ (2 * (k + 1)) / (2 * ((k : ℝ) + 1)) ≤
      -Real.log (Real.sin x) := by
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have h1 : 1 - Real.cos x ^ 2 = Real.sin x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
  have hst : 0 < Real.sin x ^ 2 := by positivity
  have habs : |Real.cos x ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]; linarith
  have hsum := sum_le_hasSum (Finset.range N)
    (fun i _ => div_nonneg (pow_nonneg (sq_nonneg _) _) (by positivity))
    (Real.hasSum_pow_div_log_of_abs_lt_one habs)
  rw [h1, Real.log_pow] at hsum
  push_cast at hsum
  have e : ∀ k : ℕ, Real.cos x ^ (2 * (k + 1)) / (2 * ((k : ℝ) + 1)) =
      1 / 2 * ((Real.cos x ^ 2) ^ (k + 1) / ((k : ℝ) + 1)) := by
    intro k; rw [← pow_mul, mul_comm (2 : ℝ), ← div_div]; ring
  simp only [e, ← Finset.mul_sum]
  linarith

/-- **The series of `C(2m, m) 4^(-m) / (2m)`.** Every partial sum is at most `log 2`. -/
theorem LogTwo_holds : LogTwo := by
  intro N
  have hc : ∀ k : ℕ, Continuous fun x => Real.cos x ^ (2 * (k + 1)) / (2 * ((k : ℝ) + 1)) :=
    fun k => (Real.continuous_cos.pow _).div_const _
  have hle : ∫ x in (0 : ℝ)..Real.pi,
      ∑ k ∈ Finset.range N, Real.cos x ^ (2 * (k + 1)) / (2 * ((k : ℝ) + 1)) ≤
        ∫ x in (0 : ℝ)..Real.pi, -Real.log (Real.sin x) :=
    intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_pos.le
      ((continuous_finsetSum _ fun k _ => hc k).intervalIntegrable 0 Real.pi)
      intervalIntegrable_log_sin.neg (fun x hx => point hx N)
  rw [intervalIntegral.integral_finsetSum (fun k _ => (hc k).intervalIntegrable 0 Real.pi),
    intervalIntegral.integral_neg, integral_log_sin_zero_pi] at hle
  simp only [intervalIntegral.integral_div, wallis] at hle
  have e : ∑ k ∈ Finset.range N, Real.pi * LoopAux.ub (k + 1) / (2 * ((k : ℝ) + 1)) =
      Real.pi * ∑ k ∈ Finset.range N,
        ((k + 1).centralBinom : ℝ) / 4 ^ (k + 1) / (2 * (k + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold LoopAux.ub
    ring
  exact le_of_mul_le_mul_left (by linarith) Real.pi_pos

end ArwHighDim.Strict
