-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
The representation (l.257-287): `(P - I) Y_N` is an independent Gaussian field of
variance `ν_*²` at every site, and `S_j Y - Y` is the odometer of that field.
-/
import D4.Proofs.Shared.S15Scenery

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

theorem S15_representation_holds (h3 : S03_origin) (h5 : S05_decomp) (h6 : S06_scalebounds)
    (h8 : S08_variance) : S15_representation := by
  intro χ hχ N hN Ω _ P _ h Fl hin ν hν j
  obtain ⟨hmZ, hZlaw⟩ := S15Scenery_law h3 h5 h6 h8 hχ hN hin hν
  have hc0 : 0 ≤ ν / nuStar := (div_pos hν (by unfold nuStar; positivity)).le
  have h1 := (S15Scenery_odometer_law j j hmZ hZlaw).comp (u := Prod.fst) measurable_fst
  have e : (fun ω x => ν / nuStar * (Sval (YN χ N h Fl ω) j x - YN χ N h Fl ω x))
      = fun ω => Sandpile.odometerOf (fun x => ν / nuStar *
          (LatticeProb.walkOp (YN χ N h Fl ω) x - YN χ N h Fl ω x)) j := by
    funext ω x
    exact (S15Scenery_odometerOf _ hc0 j x).symm
  rw [e]
  exact h1

end D4
