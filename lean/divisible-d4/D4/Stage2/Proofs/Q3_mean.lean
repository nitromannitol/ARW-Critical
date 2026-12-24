import D4.Stage2.Large
import D4.Proofs.Shared.MeanCoupling

/-! `E W(T, x)` does not depend on `x`, on every space (l.1779-1784, from l.1510-1523). -/

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

theorem Q3_mean_holds (main : MainTheorem) (m04 : M04_properties) (s14 : S14_coupling)
    (r12 : R12_tested) (r13 : R13_centre) (ng02 : NG02_jointLaw) : Q3_mean := by
  intro χ hχ Ω _ P _ X F hin Xlim D v W hc T hT
  obtain ⟨c0, hsub⟩ := MeanCoupling_along main.construction_exists s14 m04 r12 r13 χ hχ T hT
  obtain ⟨-, Ω', _, P', _, X', F', Xlim', D', v', W', Wbar, hin', hc', hW', -⟩ :=
    hsub (fun k => (k : ℝ)) tendsto_natCast_atTop_atTop
  have h := (ng02 χ hχ Ω P X F hin Xlim D v W hc Ω' P' X' F' hin' Xlim' D' v' W' hc').2 T hT
  refine ⟨Wbar, ?_⟩
  filter_upwards [h, hW'] with x h1 h2
  rw [h1, h2]

end D4

#print axioms D4.Q3_mean_holds
