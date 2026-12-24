/-
`AllStationary`: independent sites, each with the bits of the model, form a
stationary bit law.
-/
import PairedD1.Pile.Statements

open MeasureTheory ArwStacks

namespace ArwPaired

/-- The product law of a model is stationary. -/
theorem AllStationary_holds : AllStationary := by
  intro M V _ _
  refine ⟨by unfold ArwHyper.Model.all; infer_instance, fun n => ?_⟩
  have hf : ∀ i : V, Measurable fun (s : ℤ → Bool) k => s (n i + k) := fun i =>
    (M.shift (n i)).measurable
  refine ⟨Measurable.of_eval fun i => (hf i).comp (measurable_pi_apply i), ?_⟩
  unfold ArwHyper.Model.all
  refine (Measure.infinitePi_map_pi (fun _ : V => M.bits) hf).trans ?_
  congr 1
  funext i
  exact (M.shift (n i)).map_eq

end ArwPaired
