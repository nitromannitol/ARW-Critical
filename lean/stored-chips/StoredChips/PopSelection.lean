import StoredChips.Network
import ArwStacks.PopSelection
import ArwStacks.B5
import ArwStacks.PopThin

/-
Taken from `lean/arw-stacks/ArwStacks/PopSelection.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
No cycle is left among the letters at index zero with probability `det (I - P)`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical

open ArwStacks

namespace HeightStacks

universe u v

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
  [MeasurableSingletonClass Ht]

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A) (ν : Measure (Bits Ht V))

/-- `PopSelection`. -/
theorem PopSelection_holds : PopSelection net ν := by
  intro hν h
  have : IsProbabilityMeasure ν := hν.prob
  have : IsProbabilityMeasure net.dirLaw := by unfold Net.dirLaw; infer_instance
  have hF : net.law ν (net.Fev (Ht := Ht)) = net.dirLaw {e | net.Acyclic fun i => e i 0} := by
    have e : ((net.Fev (Ht := Ht)) : Set (Env Ht A))
        = {e | net.Acyclic fun i => e i 0} ×ˢ (Set.univ : Set (Bits Ht V)) := by
      ext ω
      simp [Net.Fev]
    unfold Net.law
    rw [e, Measure.prod_prod, measure_univ, mul_one]
  have hr : (net.dirLaw {e | net.Acyclic fun i => e i 0}).toReal = (1 - net.P).det := by
    have hsum : ∀ i, ∑ a, (Tail.headLaw net i a).toReal = 1 := by
      intro i
      rw [← ENNReal.toReal_sum fun a _ => (Tail.headLaw net i).apply_ne_top a,
        ← tsum_fintype (L := .unconditional _), (Tail.headLaw net i).tsum_coe, ENNReal.toReal_one]
    have hP : net.P = Matrix.of fun i j => (Tail.headLaw net i (some j)).toReal := by
      ext i j
      rw [Matrix.of_apply, Tail.headLaw_some]
    rw [hP, ← Tail.sum_acy (fun i a => (Tail.headLaw net i a).toReal) hsum,
      Tail.dirLaw_acyclic, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun c _ => ?_
      split
      · rw [ENNReal.toReal_prod]
      · rw [ENNReal.toReal_zero]
    · intro c _
      split
      · exact ENNReal.prod_ne_top fun i _ => (Tail.headLaw net i).apply_ne_top _
      · exact ENNReal.zero_ne_top
  refine ⟨lt_of_le_of_ne (hr ▸ ENNReal.toReal_nonneg) (Ne.symm (Stops.det_ne_zero net h)), ?_⟩
  rw [hF, ← hr, ENNReal.ofReal_toReal (measure_ne_top _ _)]

end HeightStacks
