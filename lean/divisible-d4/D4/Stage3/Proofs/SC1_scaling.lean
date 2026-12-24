/-
The scaling in time: the field at time `T` tested against `φ` has the law of the field at time
one tested against `φ` shrunk by `1/√T`.
-/
import D4.Stage3.Pieces
import D4.Stage2.All2

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- The lattice pairing at scale `√T N` with the shrunk test is the one at scale `N`. -/
private theorem SC1_scaling_pairing (T N : ℝ) (hT : 0 < T) (f : Z4 → ℝ) (φ : E4 → ℝ) :
    latticePairing (Real.sqrt T * N) f (shrink (1 / Real.sqrt T) 0 φ) =
      latticePairing N f φ := by
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  unfold latticePairing
  rw [integral_shrink_mul φ (embed (Real.sqrt T * N) f) (one_div_pos.2 hs) 0]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have h : embed (Real.sqrt T * N) f (0 + (1 / Real.sqrt T) • w) = embed N f w := by
    unfold embed
    congr 1
    funext i
    congr 1
    rw [zero_add, PiLp.smul_apply, smul_eq_mul]
    field_simp
  simp only [h]

theorem SC1_scaling_holds : SC1_scaling := by
  intro χ hχ Ω _ P _ X F hin Xlim D v W hcon ν hν T hT φ hφ
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  set ψ : E4 → ℝ := shrink (1 / Real.sqrt T) 0 φ with hψdef
  have hψ : IsTestFn Set.univ ψ := isTestFn_shrink hφ (one_div_pos.2 hs) 0
  have h1 := R14_finiteDim_proved ν hν T hT χ hχ Ω P X F hin Xlim D v W hcon 1
    (fun _ => φ) (fun _ => hφ)
  have h2 := R14_finiteDim_proved ν hν 1 one_pos χ hχ Ω P X F hin Xlim D v W hcon 1
    (fun _ => ψ) (fun _ => hψ)
  have hscale : Tendsto (fun N : ℝ => Real.sqrt T * N) atTop atTop :=
    tendsto_id.const_mul_atTop hs
  have h3 := h2.tendsto.comp hscale
  have h5 := tendsto_nhds_unique_of_eventuallyEq h1.tendsto h3 (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with N hN
    refine Subtype.ext ?_
    refine congrArg (fun g => Measure.map g (massesLaw ν)) ?_
    funext σ i
    have htime : 1 * (Real.sqrt T * N) ^ 2 = T * N ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hT.le, one_mul]
    show latticePairing N (fun x => Sandpile.odometer σ ⌊T * N ^ 2⌋₊ x -
        Sandpile.meanOdometer (massesLaw ν) ⌊T * N ^ 2⌋₊) φ =
      latticePairing (Real.sqrt T * N) (fun x =>
        Sandpile.odometer σ ⌊1 * (Real.sqrt T * N) ^ 2⌋₊ x -
          Sandpile.meanOdometer (massesLaw ν) ⌊1 * (Real.sqrt T * N) ^ 2⌋₊) ψ
    rw [htime]
    exact (SC1_scaling_pairing T N hT _ φ).symm)
  have h6 : IdentDistrib (fun ω (_ : Fin 1) => ν / nuStar * limitPairing P F Xlim W T φ ω)
      (fun ω (_ : Fin 1) => ν / nuStar * limitPairing P F Xlim W 1 ψ ω) P P :=
    ⟨h1.aemeasurable_limit, h2.aemeasurable_limit, congrArg Subtype.val h5⟩
  exact h6.comp (measurable_pi_apply 0)

end D4
