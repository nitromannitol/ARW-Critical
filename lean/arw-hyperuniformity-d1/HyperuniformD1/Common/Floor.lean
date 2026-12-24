import HyperuniformD1.LimitFamily.Basics

/-! Integer parts of multiples of a diverging sequence. -/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

lemma tendsto_floor_mul_div (D : ℕ → ℝ) (hD : Tendsto D atTop atTop) (z : ℝ) :
    Tendsto (fun j => (⌊D j * z⌋ : ℝ) / D j) atTop (𝓝 z) := by
  have h0 : Tendsto (fun j => (D j)⁻¹) atTop (𝓝 0) := hD.inv_tendsto_atTop
  have h1 := (tendsto_const_nhds (x := z)).sub h0
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [hD.eventually_gt_atTop 0] with j hj
    rw [le_div_iff₀ hj, sub_mul, inv_mul_cancel₀ hj.ne', mul_comm]
    exact (Int.sub_one_lt_floor _).le
  · filter_upwards [hD.eventually_gt_atTop 0] with j hj
    rw [div_le_iff₀ hj, mul_comm z]
    exact Int.floor_le _

/-- The integer input of a rational representative. -/
lemma floor_mul_ratIn (D : ℝ) (hD : 0 < D) (z : ℤ) : ⌊D * (ratIn D z : ℝ)⌋ = z := by
  have hex : ∃ a' : ℚ, ⌊D * a'⌋ = z := by
    obtain ⟨w, hw1, hw2⟩ := exists_rat_btwn (show (z : ℝ) / D < ((z : ℝ) + 1) / D from
      div_lt_div_of_pos_right (lt_add_one _) hD)
    refine ⟨w, Int.floor_eq_iff.2 ⟨?_, ?_⟩⟩
    · rw [div_lt_iff₀ hD, mul_comm] at hw1
      exact hw1.le
    · rwa [lt_div_iff₀ hD, mul_comm] at hw2
  unfold ratIn
  rw [dite_eq_left hex]
  exact hex.choose_spec

end ArwHyper
