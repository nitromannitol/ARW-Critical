/-
The outputs of an interval depend only on the stacks at its sites.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps

open ArwStacks ArwMonotonicity ArwDensity

namespace ArwHyper

/-- Two environments with the same stacks on `u+1, ..., u+m` have the same outputs there. -/
lemma Lib_Local_outS_congr (h : ℤ → ℤ) (σ σ' : LineEnv) (u : ℤ) (m : ℕ) (a c : ℤ)
    (heq : ∀ x : ℤ, u < x → x ≤ u + m → σ.1 x = σ'.1 x ∧ σ.2 x = σ'.2 x) :
    outS h σ u m a c = outS h σ' u m a c := by
  have hr : restr u m σ = restr u m σ' := by
    unfold restr
    refine Prod.ext ?_ ?_
    · funext i k
      have hi := i.2
      exact congrFun (heq (u + 1 + i.1) (by omega) (by omega)).1 k
    · funext i k
      have hi := i.2
      exact congrFun (heq (u + 1 + i.1) (by omega) (by omega)).2 k
  have hy : ysolS h σ u m a c = ysolS h σ' u m a c := by
    unfold ysolS; rw [hr]
  unfold outS
  by_cases hm : 0 < m
  · rw [dite_eq_left hm, dite_eq_left hm, hy, (heq (u + 1) (by omega) (by omega)).1,
      (heq (u + m) (by omega) le_rfl).1]
  · rw [dite_eq_right hm, dite_eq_right hm]

end ArwHyper
