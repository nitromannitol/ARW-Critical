import StoredChips.Network
import ArwStacks.AllMeasurable
import StoredChips.PopMeasurable
import StoredChips.Shared

/-
Taken from `lean/arw-stacks/ArwStacks/AllMeasurable.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
The events, the least supersolutions and the popped environment of the sampler are measurable.
-/

open MeasureTheory

open ArwStacks

namespace HeightStacks

universe u v

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
  [MeasurableSingletonClass Ht]

namespace AllMeas

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

lemma measurable_arrDep (y : Env Ht A → V → ℤ) (hy : Measurable y) (j : V) :
    Measurable fun ω : Env Ht A => net.arr ω.1 (y ω) j :=
  ArwStacks.AllMeas.measurable_arr net _ measurable_fst y hy j

lemma measurable_dL (z : V → ℤ) : Measurable fun ω : Env Ht A => dL ω.2 z :=
  measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp (measurable_dep z)).sub
    ((measurable_pi_apply i).comp (measurable_dep 0))

lemma measurableSet_Gev : MeasurableSet (net.Gev (Ht := Ht)) := by
  unfold Net.Gev
  simp only [Set.ofPred_forall, Set.ofPred_exists]
  refine MeasurableSet.iInter fun w => MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun j => ?_
  exact measurableSet_lt
    (measurable_arrDep net _ (measurable_dL fun i => -(w i : ℤ)) j).neg measurable_const

lemma measurable_zsol (t : V → ℤ) : Measurable fun ω : Env Ht A => net.zsol ω t := by
  refine ArwStacks.AllMeas.measurable_least (fun (ω : Env Ht A) z => net.Super ω t z) fun z => ?_
  unfold Net.Super
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_le
    (measurable_const.add (measurable_arrDep net _ (measurable_dep z) j)) measurable_const

lemma measurable_zL (t : V → ℤ) : Measurable fun ω : Env Ht A => net.zL ω t := by
  refine ArwStacks.AllMeas.measurable_least (fun (ω : Env Ht A) z => t ≤ net.H ω z) fun z => ?_
  simp only [Pi.le_def, Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => measurableSet_le measurable_const ?_
  change Measurable fun ω : Env Ht A => z j - net.arr ω.1 (dL ω.2 z) j
  exact measurable_const.sub (measurable_arrDep net _ (measurable_dL z) j)

end AllMeas

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (net : Net V A)

/-- `AllMeasurable`. -/
theorem AllMeasurable_holds : AllMeasurable Ht net :=
  have h := PopMeasurable_holds (Ht := Ht) net
  ⟨h.1, AllMeas.measurableSet_Gev net, AllMeas.measurable_zsol net, AllMeas.measurable_zL net,
    AllMeas.measurable_qsol net, h.2.1, h.2.2⟩

end HeightStacks
