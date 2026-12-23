import ArwHockey.Root
import ArwDensity.LossOfFixates

/-!
The mean and the variance of a Poisson number, as sums over its values.
-/

open Filter MeasureTheory ProbabilityTheory ArwDensity
open scoped Topology NNReal Nat

namespace ArwHockey

lemma hasSum_poisson (r : ℝ≥0) : HasSum (fun k : ℕ => (poissonMeasure r).real {k}) 1 := by
  simp only [poissonMeasure_real_singleton]
  exact hasSum_one_poissonMeasure r

lemma hasSum_poisson_of_integrable (r : ℝ≥0) {f : ℕ → ℝ}
    (hf : Integrable f (poissonMeasure r)) :
    HasSum (fun k : ℕ => (poissonMeasure r).real {k} * f k) (∫ k, f k ∂poissonMeasure r) := by
  simp only [poissonMeasure_real_singleton]
  exact hasSum_integral_poissonMeasure hf

/-- The variance of a Poisson number of mean `r` is `r`. -/
lemma hasSum_poisson_dev (r : ℝ≥0) :
    HasSum (fun k : ℕ => (poissonMeasure r).real {k} * ((k : ℝ) - r) ^ 2) r := by
  have h1 := hasSum_poisson_of_integrable r (integrable_cast_poisson r)
  rw [integral_cast_poisson] at h1
  have h2 := hasSum_poisson_of_integrable r (integrable_sq_poisson r).1
  rw [(integrable_sq_poisson r).2] at h2
  have h := (h2.sub (h1.mul_left (2 * (r : ℝ)))).add ((hasSum_poisson r).mul_left ((r : ℝ) ^ 2))
  have e : (r : ℝ) ^ 2 + r - 2 * r * r + r ^ 2 * 1 = (r : ℝ) := by ring
  rw [e] at h
  exact h.congr_fun fun k => by ring

end ArwHockey
