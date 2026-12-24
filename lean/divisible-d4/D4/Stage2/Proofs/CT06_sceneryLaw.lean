/-
eq:stopping at two times jointly (l.1764-1766): the odometers `(u_p, u_q)` of the masses
have the joint law of the pair of `ν / ν_* (S_j Y - Y)`.
-/
import D4.Stage2.MeanTime
import D4.Proofs.Shared.S15Scenery

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

theorem CT06_sceneryLaw_holds (h3 : S03_origin) (h5 : S05_decomp) (h6 : S06_scalebounds)
    (h8 : S08_variance) : CT06_sceneryLaw := by
  intro χ hχ N hN Ω _ P _ h Fl hin ν hν p q
  obtain ⟨hmZ, hZlaw⟩ := S15Scenery_law h3 h5 h6 h8 hχ hN hin hν
  have hc : 0 ≤ ν / nuStar := by
    have : 0 < nuStar := by
      unfold nuStar
      positivity
    exact (div_pos hν this).le
  have e : (fun ω => ((fun x => ν / nuStar * (Sval (YN χ N h Fl ω) p x - YN χ N h Fl ω x)),
        (fun x => ν / nuStar * (Sval (YN χ N h Fl ω) q x - YN χ N h Fl ω x))))
      = fun ω =>
        (Sandpile.odometerOf (fun z => ν / nuStar *
            (LatticeProb.walkOp (YN χ N h Fl ω) z - YN χ N h Fl ω z)) p,
          Sandpile.odometerOf (fun z => ν / nuStar *
            (LatticeProb.walkOp (YN χ N h Fl ω) z - YN χ N h Fl ω z)) q) := by
    funext ω
    exact Prod.ext (funext fun x => (S15Scenery_odometerOf _ hc p x).symm)
      (funext fun x => (S15Scenery_odometerOf _ hc q x).symm)
  rw [e]
  exact S15Scenery_odometer_law p q hmZ hZlaw

end D4

#print axioms D4.CT06_sceneryLaw_holds
