/-
CT02: in the coupling of the white noise with the lattice (l.1560-1570 of the text) the
masses have the law of the sandpile masses.
-/
import D4.Stage2.MeanTime
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import D4.Stage2.Proofs.Shared.CellSet

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

theorem CT02_cellLaw_holds : CT02_cellLaw := by
  intro Ω _ P _ Wn hW ν _ N hN
  set f : Sandpile.Site 4 → E4 → ℝ := fun x => (cellSet N x).indicator 1 with hf
  have hfL : ∀ x, MemLp (f x) 2 volume := fun x =>
    memLp_indicator_const 2 (cellSet_volume N hN x).1 (1 : ℝ)
      (Or.inr (by rw [(cellSet_volume N hN x).2]; exact ENNReal.ofReal_ne_top))
  have hWm : ∀ x, Measurable (Wn (f x)) := fun x => hW.measurable _ (hfL x)
  have hZm : ∀ x, Measurable fun ω => 1 + 8 * (ν * N ^ 2 * Wn (f x) ω) := fun x =>
    (((hWm x).const_mul _).const_mul _).const_add _
  refine ⟨Measurable.of_eval hZm, ?_⟩
  have hG : IsGaussianProcess
      (fun (p : (_ : Sandpile.Site 4) × Unit) ω => ν * N ^ 2 * Wn (f p.1) ω) P :=
    (hW.gaussian.comp_right fun p : (_ : Sandpile.Site 4) × Unit =>
      (⟨f p.1, hfL p.1⟩ : {g : E4 → ℝ // MemLp g 2 volume})).smul fun _ => ν * N ^ 2
  have hcov : ∀ x y, cov[fun ω => ν * N ^ 2 * Wn (f x) ω,
      fun ω => ν * N ^ 2 * Wn (f y) ω; P] = (ν * N ^ 2) ^ 2 * ∫ z, f x z * f y z := by
    intro x y
    have h1 : cov[Wn (f x), Wn (f y); P] = ∫ z, f x z * f y z := by
      rw [← hW.covariance _ _ (hfL x) (hfL y), covariance, hW.centred _ (hfL x),
        hW.centred _ (hfL y)]
      simp only [sub_zero]
    rw [covariance_const_mul_left, covariance_const_mul_right, h1]
    ring
  have hdisj : ∀ x y, x ≠ y → ∫ z, f x z * f y z = 0 := by
    intro x y hxy
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    by_cases hx : z ∈ cellSet N x
    · have hy : z ∉ cellSet N y := fun hy => hxy (funext fun i => (hx i).symm.trans (hy i))
      simp [hf, hy]
    · simp [hf, hx]
  have hI : iIndepFun (fun x ω (_ : Unit) => ν * N ^ 2 * Wn (f x) ω) P :=
    IsGaussianProcess.iIndepFun_of_covariance_eq_zero
      (X := fun x (_ : Unit) ω => ν * N ^ 2 * Wn (f x) ω) hG
      (fun x _ => ((hWm x).const_mul _).aemeasurable)
      fun x y hxy _ _ => by rw [hcov, hdisj x y hxy, mul_zero]
  have hZ : iIndepFun (fun x ω => 1 + 8 * (ν * N ^ 2 * Wn (f x) ω)) P :=
    hI.comp (fun _ g => 1 + 8 * g ()) fun _ => by fun_prop
  have hlaw : ∀ x, P.map (fun ω => ν * N ^ 2 * Wn (f x) ω) =
      gaussianReal 0 (ν ^ 2).toNNReal := by
    intro x
    have hg : HasGaussianLaw (fun ω => ν * N ^ 2 * Wn (f x) ω) P :=
      hG.hasGaussianLaw_eval ⟨x, ()⟩
    have hmean : ∫ ω, ν * N ^ 2 * Wn (f x) ω ∂P = 0 := by
      rw [integral_const_mul, hW.centred _ (hfL x), mul_zero]
    have hsq : ∫ z, f x z * f x z = N⁻¹ ^ 4 := by
      have h2 : (fun z => f x z * f x z) = (cellSet N x).indicator 1 := by
        funext z
        by_cases hx : z ∈ cellSet N x <;> simp [hf, hx]
      rw [h2, integral_indicator_one (cellSet_volume N hN x).1, measureReal_def,
        (cellSet_volume N hN x).2, ENNReal.toReal_ofReal (by positivity)]
    have hvar : Var[fun ω => ν * N ^ 2 * Wn (f x) ω; P] = ν ^ 2 := by
      rw [← covariance_self ((hWm x).const_mul _).aemeasurable, hcov, hsq]
      field_simp
    rw [hg.map_eq_gaussianReal, hmean, hvar]
  change P.map (fun ω x => 1 + 8 * (ν * N ^ 2 * Wn (f x) ω)) = massesLaw ν
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hZm).1 hZ]
  unfold massesLaw Sandpile.centeredMassLaw Sandpile.massLaw LatticeProb.iidLaw
  congr 1
  funext x
  rw [← hlaw x, Measure.map_map (by fun_prop) ((hWm x).const_mul _)]
  congr 1
  funext ω
  norm_num

end D4

#print axioms D4.CT02_cellLaw_holds
