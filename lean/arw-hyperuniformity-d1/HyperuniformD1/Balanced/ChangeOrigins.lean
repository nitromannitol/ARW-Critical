import HyperuniformD1.Balanced.Statements
import HyperuniformD1.Common.Responses
import HyperuniformD1.Common.Arrivals

/-! Changing origins, with the tail, from the shift of the two stacks. -/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

theorem ChangeOriginsStmt_holds : ChangeOriginsStmt := by
  intro good shiftId shiftLaw shiftTail lam hlam
  obtain ⟨C, hC, htail⟩ := shiftTail
  refine ⟨C, hC, fun n _ θ d j => ?_⟩
  set h : ℤ → ℤ := balanced (rhoC 1 lam) θ with hh
  have hlaw := shiftLaw lam hlam h h 0 n d j
  refine ⟨shiftEnv h h 0 n d j, fun ω => dlt h h 0 d j ω n, hlaw.2, hlaw.1 n, ?_, ?_⟩
  · filter_upwards [good lam hlam] with ω hω
    intro a c
    have key := (shiftId ω hω h h 0 n d j).2 a c
    rw [fluxAt_self] at key
    rw [resp_eq_respS_balanced, resp_eq_respS_balanced, ← hh, key]
  · intro t ht
    have htraj : ∀ i : ℕ, traj h h 0 d j i = d + i * j := by
      intro i
      simp [traj, fluxAt_self]
    have hV : ∀ i ≤ n, |(traj h h 0 d j i : ℝ)| ≤ |(d : ℝ)| + n * |(j : ℝ)| := by
      intro i hi
      rw [htraj]
      push_cast
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (abs_nonneg _)
    refine (measure_mono fun ω hω => ?_).trans (htail lam hlam h h 0 n d j _ hV t ht)
    refine ⟨n, le_rfl, ?_⟩
    have e : (dlt h h 0 d j ω n : ℝ) - traj h h 0 d j n
        = (dlt h h 0 d j ω n : ℝ) - d - n * j := by
      rw [htraj]
      push_cast
      ring
    rw [e]
    exact hω

end ArwHyper
