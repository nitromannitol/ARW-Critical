/-
The theorem of `D4/Statements.lean` from the named statements.
-/
import D4.Construction
import Sandpile.Support.TightD4Covariance

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

theorem main_of_pieces (s01 : S01_admissible) (s10 : S10_input) (s11 : S11_scaleLimit)
    (s13 : S13_pinnedGrowth) (m03 : M03_limit) (m04 : M04_properties) (h01 : H01_finitePoints)
    (h02 : H02_finiteContinuous) (h04 : H04_unique) (h07 : H07_measurable)
    (c21 : C21_coefficients) (c26 : C26_chargeLimit) (e12 : E12_evolutionLimit)
    (r04 : R04_finite) (r05 : R05_pinned) (r10 : R10_limits) (r17 : R17_lawBounds)
    (r14 : R14_finiteDim) (r15 : R15_gluing) : MainTheorem := by
  have hcons := fun χ hχ Ω (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      X F hin => construction_of_pieces s11 s13 m03 m04 h01 h02 h04 h07 c21 c26 e12 r04 r05 r10
      r17 χ hχ Ω P X F hin
  refine ⟨s01, s10, fun χ hχ Ω _ P _ X F hin => hcons χ hχ Ω _ P ‹_› X F hin, ?_, ?_⟩
  · intro ν _ n
    have hpos : Integrable (fun z : ℝ => max z 0) (gaussianReal 0 (ν ^ 2).toNNReal) :=
      ((memLp_id_gaussianReal 1).integrable le_rfl).pos_part
    exact Sandpile.Support.integrable_odometer (gaussianReal 0 (ν ^ 2).toNNReal) hpos
      (by norm_num) n 0
  · intro ν hν T hT s hs U hU
    let : MeasurableSpace (domainSobolevZero hs.le U →L[ℝ] ℝ) := borel _
    have : BorelSpace (domainSobolevZero hs.le U →L[ℝ] ℝ) := ⟨rfl⟩
    have : HasOuterApproxClosed (domainSobolevZero hs.le U →L[ℝ] ℝ) := by
      let : PseudoMetricSpace (domainSobolevZero hs.le U →L[ℝ] ℝ) := inferInstance
      infer_instance
    have key : ∀ χ : 𝓢(ℝ, ℝ), Admissible χ →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : ℝ≥0 → E4 → Ω → ℝ) (F : E4 → Ω → ℝ), IsInput χ P X F →
        ∀ Xlim D v W, IsConstruction P X F Xlim D v W →
        ∃ Γ : Ω → domainSobolevZero hs.le U →L[ℝ] ℝ, Measurable Γ ∧
          (∀ φ : testFnSubmodule U, ∀ᵐ ω ∂P,
            Γ ω (domainTestMapZero hs.le U φ) = ν / nuStar * limitPairing P F Xlim W T φ.1 ω) ∧
          TendstoInDistribution (fun N : ℝ => latticeField hs.le hU.1 ν T N) atTop Γ
            (fun _ => massesLaw ν) P := by
      intro χ hχ Ω _ P _ X F hin Xlim D v W hc
      exact r15 ν hν T hT s hs U hU.1 Ω P
        (fun φ ω => ν / nuStar * limitPairing P F Xlim W T φ ω)
        (fun m φ hφ => r14 ν hν T hT χ hχ Ω P X F hin Xlim D v W hc m φ hφ)
    obtain ⟨χ0, hχ0⟩ := s01
    obtain ⟨Ω0, _, P0, _, X0, F0, h0⟩ := s10 χ0 hχ0
    obtain ⟨Xl0, D0, v0, W0, c0⟩ := hcons χ0 hχ0 Ω0 _ P0 ‹_› X0 F0 h0
    obtain ⟨Γ0, _, _, hd0⟩ := key χ0 hχ0 Ω0 P0 X0 F0 h0 Xl0 D0 v0 W0 c0
    refine ⟨P0.map Γ0, ?_⟩
    intro χ hχ Ω _ P _ X F hin Xlim D v W hc
    obtain ⟨Γ, hm, ht, hd⟩ := key χ hχ Ω P X F hin Xlim D v W hc
    exact ⟨Γ, hm, tendstoInDistribution_unique _ hd hd0, ht, hd⟩

end D4
