/-
The Poisson law of mean `p` is a probability with mean `p` and finite exponential moments.
-/
import StoredChipsThreshold.InputLaw

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace HeightStacks.Threshold

theorem poissonLaw_holds : PoissonLaw := by
  intro p
  have hsum : HasSum (fun n : ℕ => Real.exp (-p) * (p : ℝ) ^ n / n.factorial * (n : ℝ)) p := by
    have e : ∀ n : ℕ, Real.exp (-p) * (p : ℝ) ^ (n + 1) / (n + 1).factorial * ((n + 1 : ℕ) : ℝ)
        = p * (Real.exp (-p) * (p : ℝ) ^ n / n.factorial) := by
      intro n
      have h1 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      have h2 : ((n : ℝ) + 1) ≠ 0 := by positivity
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      field_simp
    have h := (hasSum_one_poissonMeasure p).mul_left (p : ℝ)
    rw [mul_one] at h
    simp_rw [← e] at h
    have h3 := (hasSum_nat_add_iff
      (f := fun n : ℕ => Real.exp (-p) * (p : ℝ) ^ n / n.factorial * (n : ℝ)) 1).1 h
    simpa using h3
  refine ⟨inferInstance, ?_, 1, one_pos, ?_⟩
  · rw [integral_poissonMeasure]
    exact hsum.tsum_eq
  · rw [integrable_poissonMeasure_iff]
    have h := (Real.summable_pow_div_factorial ((p : ℝ) * Real.exp 1)).mul_left (Real.exp (-p))
    refine h.congr fun n => ?_
    rw [Real.norm_eq_abs, Real.abs_exp, one_mul, mul_pow, ← Real.exp_nat_mul, mul_one]
    ring

end HeightStacks.Threshold
