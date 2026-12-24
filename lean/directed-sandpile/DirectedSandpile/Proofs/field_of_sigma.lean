import DirectedSandpile.Defs
import Mathlib

/-! The theorem for a random background on any probability space follows from the theorem
for its law. -/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

/-- The theorem on an arbitrary probability space. -/
theorem field_of_sigma : MainTheoremSigma → MainTheoremField.{u} := by
  intro h d hd Ω _ μ _ η hη ηmin ηmax hP hmax
  obtain ⟨w, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    h d hd (μ.map η) ηmin ηmax hP hmax
  refine ⟨w, s, h1, h2, h3, h4, h5, ae_of_ae_map hη.aemeasurable h6, h7, h8, h9,
    ae_of_ae_map hη.aemeasurable h10, ?_⟩
  have e : ∫ η', ((η' 0 : ℤ) : ℝ) ∂(μ.map η) = ∫ a, ((η a 0 : ℤ) : ℝ) ∂μ :=
    integral_map hη.aemeasurable
      ((measurable_from_top (f := fun k : ℤ => (k : ℝ))).comp
        (measurable_pi_apply (0 : Pt d))).aestronglyMeasurable
  rw [e] at h11
  exact h11

end DirectedSandpile
