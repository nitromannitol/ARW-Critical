import HyperuniformD1.LimitFamily.Steps
import HyperuniformD1.LimitFamily.Basics

/-! Two elementary limits. -/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- A small `γ` makes the second term of the increase bound small. -/
lemma exists_small_gamma {b t C η : ℝ} (hb : 0 < b) (hη : 0 < η) :
    ∃ g : ℝ, 0 < g ∧ g < 1 / 4 ∧ C * (g ^ b * (t + Real.log (2 / g))) ≤ η := by
  have h0 : Tendsto (fun g : ℝ => g ^ b) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 b (Or.inr hb.le)).tendsto
    rw [Real.zero_rpow hb.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h1 := tendsto_log_mul_rpow_nhdsGT_zero hb
  have h2 : Tendsto (fun g : ℝ => C * ((t + Real.log 2) * g ^ b - Real.log g * g ^ b))
      (𝓝[>] 0) (𝓝 (C * ((t + Real.log 2) * 0 - 0))) :=
    ((h0.const_mul _).sub h1).const_mul C
  rw [mul_zero, sub_zero, mul_zero] at h2
  have h3 : ∀ᶠ g in 𝓝[>] (0 : ℝ),
      C * ((t + Real.log 2) * g ^ b - Real.log g * g ^ b) < η := h2.eventually_lt_const hη
  have h4 : ∀ᶠ g in 𝓝[>] (0 : ℝ), g < 1 / 4 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  have h5 : ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g := self_mem_nhdsWithin
  obtain ⟨g, ⟨hg3, hg4⟩, hg5⟩ := ((h3.and h4).and h5).exists
  refine ⟨g, hg5, hg4, le_of_eq_of_le ?_ hg3.le⟩
  rw [Real.log_div two_ne_zero hg5.ne']
  ring

end ArwHyper
