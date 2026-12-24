import D4.Stage2.NonGauss
import D4.Construction
import D4.Proofs.Shared.MeanCoupling

/-! eq:meanlimit along all real `N` (l.1505-1524): along a subsequence of any sequence the
centred mean tends to `c₀` plus the mean of `W(T)` on a coupling, and that mean is the same
on every space. -/

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

theorem MT01_meanLimit_holds (s11 : S11_scaleLimit) (s13 : S13_pinnedGrowth)
    (s14 : S14_coupling) (m03 : M03_limit) (m04 : M04_properties)
    (h01 : H01_finitePoints) (h02 : H02_finiteContinuous) (h04 : H04_unique)
    (h07 : H07_measurable) (c21 : C21_coefficients) (c26 : C26_chargeLimit)
    (e12 : E12_evolutionLimit) (r04 : R04_finite) (r05 : R05_pinned) (r10 : R10_limits)
    (r12 : R12_tested) (r13 : R13_centre) (r17 : R17_lawBounds) (ng02 : NG02_jointLaw) :
    MT01_meanLimit := by
  intro χ hχ T hT
  obtain ⟨c0, hsub⟩ := MeanCoupling_along (fun χ hχ Ω _ P _ X F hin =>
      construction_of_pieces s11 s13 m03 m04 h01 h02 h04 h07 c21 c26 e12 r04 r05 r10 r17
        χ hχ Ω P X F hin) s14 m04 r12 r13 χ hχ T hT
  -- the value along the integers
  obtain ⟨-, Ω, _, P, _, X, F, Xlim, D, v, W, Wbar, hin, hc, hW, -⟩ :=
    hsub (fun k => (k : ℝ)) tendsto_natCast_atTop_atTop
  refine ⟨c0 + Wbar, tendsto_of_subseq_tendsto fun ns hns => ?_⟩
  obtain ⟨t, Ω', _, P', _, X', F', Xlim', D', v', W', Wbar', hin', hc', hW', hlim⟩ := hsub ns hns
  have heq : Wbar = Wbar' := by
    have h := (ng02 χ hχ Ω P X F hin Xlim D v W hc Ω' P' X' F' hin' Xlim' D' v' W' hc').2 T hT
    obtain ⟨x, hx, h1, h2⟩ := (h.and (hW.and hW')).exists
    rw [← h1, ← h2, hx]
  exact ⟨t, heq ▸ hlim⟩

end D4

#print axioms D4.MT01_meanLimit_holds
