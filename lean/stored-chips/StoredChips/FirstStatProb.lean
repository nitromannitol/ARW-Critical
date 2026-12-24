import StoredChips.Network
import StoredChips.FirstCut
import ArwStacks.BNet
import StoredChips.Claims.ShiftsAndInverseEquation
import StoredChips.Claims.SourceShift

/-
Taken from `lean/arw-stacks/ArwStacks/FirstStatProb.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
`StatProb` of `FirstCut.lean`: the terminal law of the walk on a finite set is a probability.
-/

open MeasureTheory Filter Matrix ProbabilityTheory
open ArwMonotonicity ArwDensity
open scoped ENNReal Topology Classical

open ArwStacks

namespace HeightStacks

namespace Fi

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
  [MeasurableSingletonClass Ht]

theorem StatProb_of (hT4a : T4a) (hP4a : P4a) : StatProb Ht := by
  intro d _ V ν hstat
  have := hstat.prob
  have : IsProbabilityMeasure (HeightStacks.gridNet d V).dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure ((gridNet d V).law ν) := by unfold Net.law; infer_instance
  obtain ⟨hdet, hF⟩ := (hP4a Ht V _ (HeightStacks.gridNet d V) ν).1 hstat
    (ArwStacks.GridTransient_holds d V)
  have h0 : (gridNet d V).law ν (gridNet d V).Fev ≠ 0 := by
    rw [hF.1]
    exact (ENNReal.ofReal_pos.2 hdet).ne'
  have : IsProbabilityMeasure ((gridNet d V).lawF ν) := cond_isProbabilityMeasure h0
  have hm : Measurable fun ω : Env Ht fun _ : V => Fin d × Bool => (gridNet d V).eta ω 1 := by
    refine Measurable.of_eval fun i => ?_
    have he : Measurable fun q : Seq Ht × ℤ => q.1 q.2 :=
      measurable_from_prod_countable_left fun k =>
        (measurable_pi_apply k).comp (comap_measurable (Seq.val (Ht := Ht)))
    exact he.comp (((measurable_pi_apply i).comp measurable_snd).prodMk
      ((measurable_pi_apply i).comp ((hT4a Ht V _ (HeightStacks.gridNet d V)).1.2.2.1 1)))
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance

end Fi

end HeightStacks
