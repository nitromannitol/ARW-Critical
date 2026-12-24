import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.Topology.Compactness.Compact

/-!
A projective family of finite measures on the finite products of one finite set has a limit. The
cylinders are closed in a compact space, so the content of the family is continuous at the empty
set.
-/

open MeasureTheory Filter

namespace HeightStacks

theorem exists_isProjectiveLimit_of_finite {ι X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : ∀ J : Finset ι, Measure (J → X)) [∀ J, IsFiniteMeasure (P J)]
    (hP : IsProjectiveMeasureFamily (α := fun _ => X) P) :
    ∃ μ : Measure (ι → X), IsProjectiveLimit (α := fun _ => X) μ P := by
  let : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  have hclosed : ∀ s ∈ measurableCylinders (fun _ : ι => X), IsClosed s := by
    intro s hs
    obtain ⟨J, S, -, rfl⟩ := (mem_measurableCylinders s).1 hs
    exact (isClosed_discrete S).preimage (continuous_pi fun j => continuous_apply j.1)
  have hsub : (projectiveFamilyContent hP).IsSigmaSubadditive := by
    refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum isSetRing_measurableCylinders
      fun f hf hU hd => ?_
    refine addContent_iUnion_eq_sum_of_tendsto_zero isSetRing_measurableCylinders _
      (fun s _ => projectiveFamilyContent_ne_top hP) (fun s hs hmono hempty => ?_) hf hU hd
    obtain ⟨n, hn⟩ : ∃ n, s n = ∅ := by
      by_contra h
      simp only [not_exists, ← ne_eq, ← Set.nonempty_iff_ne_empty] at h
      have := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed s
        (fun n => hmono (Nat.le_succ n)) h (hclosed _ (hs 0)).isCompact fun n => hclosed _ (hs n)
      rw [hempty] at this
      exact Set.not_nonempty_empty this
    refine tendsto_atTop_of_eventually_const (i₀ := n) fun m hm => ?_
    rw [Set.subset_eq_empty (hmono hm) hn, addContent_empty]
  refine ⟨(projectiveFamilyContent hP).measure isSetSemiring_measurableCylinders
    generateFrom_measurableCylinders.ge hsub, fun J => ?_⟩
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply (Finset.measurable_restrict J) hS]
  exact (AddContent.measure_eq _ _ generateFrom_measurableCylinders.symm hsub
    (cylinder_mem_measurableCylinders J S hS)).trans (projectiveFamilyContent_cylinder hP hS)

end HeightStacks
