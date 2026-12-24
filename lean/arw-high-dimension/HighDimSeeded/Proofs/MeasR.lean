/-
The range and the number of jumps of the walk are measurable with values in `ℕ∞`.
-/
import HighDimSeeded.UpperPieces
import HighDimSeeded.Proofs.TailJ

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded

lemma MeasR_of_ennreal {α : Type*} [MeasurableSpace α] (f : α → ℕ∞)
    (hf : Measurable fun a => (f a : ℝ≥0∞)) : Measurable f := by
  refine measurable_to_countable' fun n => ?_
  have : f ⁻¹' {n} = (fun a => (f a : ℝ≥0∞)) ⁻¹' {(n : ℝ≥0∞)} := by
    ext a
    simp
  rw [this]
  exact hf (measurableSet_singleton _)

theorem MeasRStmt_holds : MeasRStmt := fun _ =>
  ⟨MeasR_of_ennreal _ TailJ_R_meas, MeasR_of_ennreal _ TailJ_J_meas⟩

end ArwHighDim.Seeded
