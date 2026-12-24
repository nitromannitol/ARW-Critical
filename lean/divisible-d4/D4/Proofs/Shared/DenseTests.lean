/-
Countably many compactly supported tests, supported in a ball, approximate uniformly every test
supported in that ball.
-/
import D4.Pieces.Evolution

open MeasureTheory Filter
open scoped Topology CompactlySupported

namespace D4

lemma exists_dense_tests_ball {X : Type*} [MetricSpace X] [ProperSpace X] (x0 : X) (n : ℕ) :
    ∃ D : Set C_c(X, ℝ), D.Countable ∧
      (∀ d ∈ D, ∀ x ∉ Metric.closedBall x0 (n : ℝ), d x = 0) ∧
      ∀ f : C_c(X, ℝ), (∀ x ∉ Metric.closedBall x0 (n : ℝ), f x = 0) → ∀ ε > (0 : ℝ),
        ∃ d ∈ D, ∀ x, |f x - d x| ≤ ε := by
  set Q : Set X := Metric.closedBall x0 (n : ℝ)
  have : CompactSpace Q := isCompact_iff_compactSpace.1 (isCompact_closedBall x0 (n : ℝ))
  set V : Set C_c(X, ℝ) := {f | ∀ x ∉ Q, f x = 0}
  set res : V → C(Q, ℝ) := fun f => (f.1 : C(X, ℝ)).restrict Q with hres
  obtain ⟨c, hc, hcd⟩ := TopologicalSpace.exists_countable_dense (Set.range res)
  choose pre hpre using fun y : Set.range res => y.2
  refine ⟨(fun y => (pre y).1) '' c, hc.image _, ?_, ?_⟩
  · rintro d ⟨y, -, rfl⟩ x hx
    exact (pre y).2 x hx
  · intro f hf ε hε
    obtain ⟨y, hy, hyc⟩ := Metric.dense_iff.1 hcd ⟨res ⟨f, hf⟩, Set.mem_range_self _⟩ ε hε
    refine ⟨(pre y).1, ⟨y, hyc, rfl⟩, fun x => ?_⟩
    by_cases hx : x ∈ Q
    · have h1 : dist (res (pre y)) (res ⟨f, hf⟩) < ε := by
        rw [hpre y]
        exact Metric.mem_ball.1 hy
      have h2 := (ContinuousMap.dist_apply_le_dist (f := res (pre y))
        (g := res ⟨f, hf⟩) ⟨x, hx⟩).trans h1.le
      rw [dist_comm, Real.dist_eq] at h2
      exact h2
    · rw [hf x hx, (pre y).2 x hx, sub_zero, abs_zero]
      exact hε.le

end D4
