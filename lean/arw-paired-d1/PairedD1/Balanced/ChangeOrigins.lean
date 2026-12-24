/-
Changing origins, with the tail (line 418), from the shift of the two stacks.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Balanced.Statements

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- The responses of the limit family are those of the system with the balanced source. -/
lemma ChangeOriginsStmt_resp (lam : Model) (θ : ℝ) (ω : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ) :
    resp lam θ ω u m a c = respS (balanced (lam.rho) θ) ω u m a c := by
  unfold resp respS outS
  split_ifs with hm
  · rfl
  · rfl

lemma ChangeOriginsStmt_flux (h : ℤ → ℤ) (u j : ℤ) (i : ℕ) : fluxAt h h u j i = j := by
  simp [fluxAt]

theorem ChangeOriginsStmt_holds (𝓜 : Set Model) : ChangeOriginsStmt 𝓜 := by
  intro good shiftId shiftLaw shiftTail lam hlam
  obtain ⟨C, hC, htail⟩ := shiftTail
  refine ⟨C, hC, fun n _ θ d j => ?_⟩
  set h : ℤ → ℤ := balanced (lam.rho) θ with hh
  have hlaw := shiftLaw lam hlam h h 0 n d j
  refine ⟨shiftEnv h h 0 n d j, fun ω => dlt h h 0 d j ω n, hlaw.2, hlaw.1 n, ?_, ?_⟩
  · filter_upwards [good lam hlam] with ω hω
    intro a c
    have key := (shiftId ω hω h h 0 n d j).2 a c
    rw [ChangeOriginsStmt_flux] at key
    rw [ChangeOriginsStmt_resp, ChangeOriginsStmt_resp, ← hh, key]
  · intro t ht
    have htraj : ∀ i : ℕ, traj h h 0 d j i = d + i * j := by
      intro i
      simp [traj, ChangeOriginsStmt_flux]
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
