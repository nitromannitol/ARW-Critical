/-
The exponential moment of a Lipschitz function of finitely many standard normal variables,
from the Gaussian concentration theorem of the library.
-/
import D4.Stage3.Pieces
import LatticeProb.Prob.GaussianComparisonInequalities.GaussLipConcentration
import LatticeProb.Prob.GaussianConcentrationAndLogSobolev.GaussEuclideanPushforward

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

theorem CN2_gaussExp_holds : CN2_gaussExp := by
  intro n f K hK hf
  set F : EuclideanSpace ℝ (Fin n) → ℝ := fun z => f (WithLp.ofLp z) with hF
  have hlip : LipschitzWith K.toNNReal F := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    have hd : dist a b = Real.sqrt (∑ i, (a.ofLp i - b.ofLp i) ^ 2) := by
      rw [EuclideanSpace.dist_eq]
      simp only [Real.dist_eq, sq_abs]
    rw [Real.dist_eq, Real.coe_toNNReal K hK, hd]
    exact hf _ _
  have hfc : Continuous f := by
    have h : f = fun z => F (WithLp.toLp 2 z) := rfl
    rw [h]
    exact hlip.continuous.comp (PiLp.continuous_toLp 2 fun _ : Fin n => ℝ)
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin n))).map WithLp.ofLp = stdPi n :=
    LatticeProb.GaussConc.gaussEuclid_map_ofLp n
  have hof : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) :=
    WithLp.measurable_ofLp (p := 2) (Fin n → ℝ)
  have hint : ∀ g : (Fin n → ℝ) → ℝ, Continuous g →
      ∫ z, g z ∂stdPi n = ∫ x, g x.ofLp ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    intro g hg
    rw [← hmap, integral_map hof.aemeasurable hg.aestronglyMeasurable]
  have hable : ∀ g : (Fin n → ℝ) → ℝ, Continuous g →
      Integrable (fun x => g x.ofLp) (stdGaussian (EuclideanSpace ℝ (Fin n))) →
      Integrable g (stdPi n) := by
    intro g hg h
    rw [← hmap]
    exact (integrable_map_measure hg.aestronglyMeasurable hof.aemeasurable).2 h
  refine ⟨hable f hfc (LatticeProb.GaussConc.integrable_of_lipschitz hlip), fun l => ?_⟩
  have hmean : ∫ w, f w ∂stdPi n = ∫ y, F y ∂stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    hint f hfc
  have hgc : Continuous fun z => Real.exp (l * (f z - ∫ w, f w ∂stdPi n)) :=
    (continuous_const.mul (hfc.sub continuous_const)).rexp
  refine ⟨hable _ hgc ?_, ?_⟩
  · rw [hmean]
    exact LatticeProb.GaussConc.integrable_exp_of_lipschitz hlip l
  · rw [hint _ hgc, hmean]
    refine (LatticeProb.GaussConc.mgf_le_of_lipschitz hlip l).trans (Real.exp_le_exp.2 ?_)
    rw [Real.coe_toNNReal K hK]
    have hp : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have h0 : 0 ≤ l ^ 2 * K ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hp h0]

end D4
