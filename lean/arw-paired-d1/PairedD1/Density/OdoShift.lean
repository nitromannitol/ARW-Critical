/-
Translation of the odometer of an arbitrary set and of the law of the stacks: `OdoShift`.
-/
import PairedD1.Density.Statements

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwPaired

theorem OdoShift_holds (hF : ArwSOdo.SOdoFacts 1) : OdoShift := by
  refine ⟨fun z V ω y => ?_, fun r z => ?_⟩
  · apply le_antisymm
    · refine iSup₂_le fun W hW => ?_
      have h1 : (W.image fun w => w + z).image (fun w => w - z) = W := by
        rw [Finset.image_image]
        simp [Function.comp_def]
      have h2 := hF.translate z (W.image fun w => w + z) ω.1 ω.2 y
      rw [h1] at h2
      have hsub : (↑(W.image fun w => w + z) : Set (Site 1)) ⊆ V := by
        intro v hv
        rw [Finset.mem_coe, Finset.mem_image] at hv
        obtain ⟨w, hw, rfl⟩ := hv
        obtain ⟨t, ht, rfl⟩ := hW hw
        simpa using ht
      exact le_of_eq_of_le h2 (le_iSup₂
        (f := fun (U : Finset (Site 1)) (_ : (↑U : Set (Site 1)) ⊆ V) => sOdoV 1 U ω (y + z))
        _ hsub)
    · refine iSup₂_le fun W hW => ?_
      have h2 := hF.translate z W ω.1 ω.2 y
      have hsub : (↑(W.image fun w => w - z) : Set (Site 1)) ⊆ (fun w => w - z) '' V := by
        rw [Finset.coe_image]
        exact Set.image_mono hW
      refine le_of_eq_of_le h2.symm (le_iSup₂
        (f := fun (U : Finset (Site 1))
          (_ : (↑U : Set (Site 1)) ⊆ (fun w => w - z) '' V) => sOdoV 1 U (pileShift z ω) y)
        _ hsub)
  · have hp : MeasurePreserving (ArwSOdo.shiftCfg z : (Site 1 → ℕ) → Site 1 → ℕ)
        (Measure.infinitePi fun _ : Site 1 => poissonMeasure r)
        (Measure.infinitePi fun _ : Site 1 => poissonMeasure r) := by
      have h := Measure.infinitePi_map_piCongrLeft (fun _ : Site 1 => poissonMeasure r)
        (Equiv.subRight z)
      have e : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Site 1 => ℕ) (Equiv.subRight z))
          = ArwSOdo.shiftCfg z := by
        funext f y
        have hy : y = Equiv.subRight z (y + z) := by simp
        conv_lhs => rw [hy]
        exact MeasurableEquiv.piCongrLeft_apply_apply (Equiv.subRight z)
          (β := fun _ : Site 1 => ℕ) f (y + z)
      rw [e] at h
      exact ⟨Measurable.of_eval fun y => measurable_pi_apply _, h⟩
    exact hp.prod (hF.law_shift z)

end ArwPaired
