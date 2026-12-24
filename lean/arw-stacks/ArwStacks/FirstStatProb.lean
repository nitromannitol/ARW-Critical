/-
`StatProb` of `FirstCut.lean`: the terminal law of the walk on a finite set is a probability.
-/
import ArwStacks.FirstCut
import ArwStacks.BNet
import ArwStacks.AllMeasurable
import ArwStacks.SelectionProb

open MeasureTheory Filter Matrix ProbabilityTheory
open ArwMonotonicity ArwDensity
open scoped ENNReal Topology Classical

namespace ArwStacks

namespace Fi

theorem StatProb_of : StatProb := by
  intro d _ V ν hstat
  have := hstat.prob
  have : IsProbabilityMeasure (gridNet d V).dirLaw := by unfold Net.dirLaw; infer_instance
  have : IsProbabilityMeasure ((gridNet d V).law ν) := by unfold Net.law; infer_instance
  obtain ⟨hdet, hF⟩ := (SelectionProb_holds (net := gridNet d V) (ν := ν)) hstat
    (GridTransient_holds d V)
  have h0 : (gridNet d V).law ν (gridNet d V).Fev ≠ 0 := by
    rw [hF.1]
    exact (ENNReal.ofReal_pos.2 hdet).ne'
  have : IsProbabilityMeasure ((gridNet d V).lawF ν) := cond_isProbabilityMeasure h0
  have hm : Measurable fun ω => (gridNet d V).eta ω 1 := by
    refine Measurable.of_eval fun i => ?_
    have he : Measurable fun q : (ℤ → Bool) × ℤ => q.1 q.2 :=
      measurable_from_prod_countable_left fun k => measurable_pi_apply k
    exact he.comp (((measurable_pi_apply i).comp measurable_snd).prodMk
      ((measurable_pi_apply i).comp ((AllMeasurable_holds (net := gridNet d V)).2.2.1 1)))
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance

end Fi

end ArwStacks
