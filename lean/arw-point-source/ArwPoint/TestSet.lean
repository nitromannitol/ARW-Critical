/-
A countable family of test functions on the open cube which is dense for the uniform distance of
the functions and of their first derivatives: the pairs of a test function and its derivative,
restricted to a fixed closed cube, lie in a second countable space of continuous functions.
-/
import ArwPoint.TestC2

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

variable {d : ℕ}

/-- Countably many of the test functions supported in a compact set approximate all of them,
together with their first derivatives. -/
private lemma exists_countable_dense_fderiv (A : ℝ) {K : Set (E d)} (hK : IsCompact K) :
    ∃ D : Set (E d → ℝ), D.Countable ∧ (∀ φ ∈ D, IsTest A φ ∧ tsupport φ ⊆ K) ∧
      ∀ φ : E d → ℝ, IsTest A φ → tsupport φ ⊆ K → ∀ ε : ℝ, 0 < ε → ∃ ψ ∈ D,
        ∀ x, |φ x - ψ x| ≤ ε ∧ ‖fderiv ℝ φ x - fderiv ℝ ψ x‖ ≤ ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let S := {φ : E d → ℝ // IsTest A φ ∧ tsupport φ ⊆ K}
  let f : S → C(K, ℝ × (E d →L[ℝ] ℝ)) := fun φ =>
    ⟨fun x => (φ.1 x, fderiv ℝ φ.1 x),
      (φ.2.1.1.continuous.comp continuous_subtype_val).prodMk
        ((φ.2.1.1.continuous_fderiv (by simp)).comp continuous_subtype_val)⟩
  obtain ⟨t, htsub, htc, htd⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace (Set.range f)).exists_countable_dense_subset
  have hpre : ∀ g : t, ∃ φ : S, f φ = g.1 := fun g => htsub g.2
  choose pre hpre using hpre
  have : Countable t := htc.to_subtype
  refine ⟨Set.range fun g : t => (pre g).1, Set.countable_range _, ?_, ?_⟩
  · rintro φ ⟨g, rfl⟩
    exact (pre g).2
  intro φ hφ hφK ε hε
  have hmem : f ⟨φ, hφ, hφK⟩ ∈ closure t := htd ⟨_, rfl⟩
  obtain ⟨g, hg, hdist⟩ :=
    (Metric.mem_closure_iff (α := C(K, ℝ × (E d →L[ℝ] ℝ)))).1 hmem ε hε
  refine ⟨(pre ⟨g, hg⟩).1, ⟨⟨g, hg⟩, rfl⟩, fun x => ?_⟩
  by_cases hx : x ∈ K
  · have h1 : dist (f ⟨φ, hφ, hφK⟩ ⟨x, hx⟩) (f (pre ⟨g, hg⟩) ⟨x, hx⟩) ≤ ε := by
      rw [hpre ⟨g, hg⟩]
      exact (ContinuousMap.dist_apply_le_dist _).trans hdist.le
    rw [Prod.dist_eq, max_le_iff, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs] at h1
    exact h1
  · have h1 : x ∉ tsupport φ := fun h => hx (hφK h)
    have h2 : x ∉ tsupport (pre ⟨g, hg⟩).1 := fun h => hx ((pre ⟨g, hg⟩).2.2 h)
    rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2,
      fderiv_of_notMem_tsupport ℝ h1, fderiv_of_notMem_tsupport ℝ h2]
    simp [hε.le]

theorem TestSet_holds : TestSet := by
  intro d A hA
  choose D hDc hDt hDd using fun j : ℕ =>
    exists_countable_dense_fderiv (d := d) A (isCompact_innerBox A j)
  refine ⟨⋃ j, D j, Set.countable_iUnion hDc, ?_, ?_⟩
  · intro φ hφ
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hφ
    exact (hDt j φ hj).1
  intro φ hφ
  obtain ⟨j, hj⟩ := exists_subset_innerBox hA hφ.2.1 hφ.2.2
  refine ⟨innerBox A j, isCompact_innerBox A j, innerBox_subset hA j, fun ε hε => ?_⟩
  obtain ⟨ψ, hψ, hclose⟩ := hDd j φ hφ hj ε hε
  exact ⟨ψ, Set.mem_iUnion.2 ⟨j, hψ⟩, (hDt j ψ hψ).2, hj, hclose⟩

end ArwPoint
