-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
import D4.Pieces.Removal
import D4.Pieces.Scales
import D4.Proofs.Shared.CouplingData

/-! The mean on a coupling (l.1505-1524): along a subsequence of any sequence the centred
mean tends to `c₀` plus the mean of `W(T)`, which is constant in space. -/

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

theorem MeanCoupling_along
    (hex : ∀ (χ : 𝓢(ℝ, ℝ)), Admissible χ →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F →
      ∃ Xlim D v W, IsConstruction P X F Xlim D v W)
    (s14 : S14_coupling) (m04 : M04_properties) (r12 : R12_tested) (r13 : R13_centre)
    (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) (T : ℝ) (hT : 0 < T) :
    ∃ c0 : ℝ, ∀ ns : ℕ → ℝ, Tendsto ns atTop atTop → ∃ t : ℕ → ℕ,
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ) (Xlim : (E4 → ℝ) → Ω → ℝ)
        (D : ℕ → Ω → Measure E4) (v : ℕ → ℕ → Ω → ℝ → E4 → ℝ≥0∞) (W : ℝ → Ω → E4 → ℝ)
        (Wbar : ℝ), IsInput χ P X F ∧ IsConstruction P X F Xlim D v W ∧
        (∀ᵐ x : E4, ∫ ω, W T ω x ∂P = Wbar) ∧
        Tendsto (fun k => Sandpile.meanOdometer (massesLaw nuStar) ⌊T * ns (t k) ^ 2⌋₊ -
          mlat (Vsc χ (ns (t k)))) atTop (𝓝 (c0 + Wbar)) := by
  obtain ⟨c0, h12⟩ := r12 χ hχ T hT
  refine ⟨c0, ?_⟩
  intro ns hns
  obtain ⟨t, Ω, _, P, _, h, Fl, X, F, Xlim, D, v, W, hcd, hc⟩ :=
    CouplingData_exists hex s14 m04 χ hχ ns hns
  have h12' := h12 Ω P _ h Fl X F Xlim D hcd v W hc
  obtain ⟨Wbar, hWbar, hmean⟩ := r13 χ hχ T hT c0 Ω P _ h Fl X F Xlim D hcd v W hc h12'
  exact ⟨t, Ω, inferInstance, P, inferInstance, X, F, Xlim, D, v, W, Wbar, hcd.coupling.input,
    hc, hWbar, hmean⟩

end D4
