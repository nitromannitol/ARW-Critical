/-
The mean number of jumps from a stationary start is the Green matrix applied to the addition.
-/
import ArwStacks.RestPush
import ArwStacks.MeanJumps

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity

namespace ArwStacks

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

theorem MeanJumpsStationary_holds (net : Net V A) (ν : Measure (Bits V)) :
    MeanJumpsStationary net ν := by
  intro hstat htr t i
  obtain ⟨hPm, hmap⟩ := Push.map_Phi_zero net ν hstat htr
  have hmeas : AllMeasurable net := AllMeasurable_holds net
  have hfm : Measurable fun ω : Env A => (dL ω.2 (net.zL ω t) i : ℝ) := by
    have h1 : Measurable fun p : (V → ℤ) × Env A => dL p.2.2 p.1 i :=
      measurable_from_prod_countable_right fun z =>
        (measurable_pi_apply i).comp (AllMeas.measurable_dL z)
    exact (measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      (h1.comp ((hmeas.2.2.2.1 t).prodMk measurable_id))
  have hae : (fun w => (dL (net.Phi 0 w).2 (net.zL (net.Phi 0 w) t) i : ℝ))
      =ᵐ[net.lawF ν] fun w => (net.ysol w t i : ℝ) - (net.ysol w 0 i : ℝ) := by
    filter_upwards [Push.ae_dL_zL net ν hstat htr t] with w h
    rw [h]
    push_cast [Pi.sub_apply]
    rfl
  obtain ⟨hit, hvt⟩ := MeanJumps_holds (net := net) (ν := ν) hstat htr t i
  obtain ⟨hi0, hv0⟩ := MeanJumps_holds (net := net) (ν := ν) hstat htr 0 i
  refine ⟨?_, ?_⟩
  · rw [← hmap]
    exact (integrable_map_measure hfm.aestronglyMeasurable hPm.aemeasurable).2
      ((hit.sub hi0).congr hae.symm)
  · rw [← hmap, integral_map hPm.aemeasurable hfm.aestronglyMeasurable, integral_congr_ae hae,
      integral_sub hit hi0, hvt, hv0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.zero_apply, Int.cast_zero]
    ring

end ArwStacks
