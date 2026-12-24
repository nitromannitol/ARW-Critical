/-
The law of a finite centred Gaussian family is determined by its covariances.
-/
import D4.Pieces.Charge

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

lemma gauss_integral_lin {Ξ I : Type*} [MeasurableSpace Ξ] [Fintype I] (ν : Measure Ξ)
    [IsProbabilityMeasure ν] (L : StrongDual ℝ (I → ℝ)) (c : I → ℝ)
    (hL : ∀ v : I → ℝ, L v = ∑ i, c i * v i) (Z : I → Ξ → ℝ) (hZ : ∀ i, MemLp (Z i) 2 ν)
    (hZ0 : ∀ i, ∫ ω, Z i ω ∂ν = 0) : ∫ v, L v ∂(ν.map (fun ω i => Z i ω)) = 0 := by
  have hm : AEMeasurable (fun ω i => Z i ω) ν :=
    AEMeasurable.of_eval fun i => (hZ i).aestronglyMeasurable.aemeasurable
  rw [integral_map hm L.continuous.aestronglyMeasurable]
  simp only [hL]
  rw [integral_finsetSum _ fun i _ => ((hZ i).integrable (by norm_num)).const_mul _]
  exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, hZ0 i, mul_zero]

lemma gauss_variance_lin {Ξ I : Type*} [MeasurableSpace Ξ] [Fintype I] (ν : Measure Ξ)
    [IsProbabilityMeasure ν] (L : StrongDual ℝ (I → ℝ)) (c : I → ℝ)
    (hL : ∀ v : I → ℝ, L v = ∑ i, c i * v i) (Z : I → Ξ → ℝ) (hZ : ∀ i, MemLp (Z i) 2 ν) :
    Var[L; ν.map (fun ω i => Z i ω)] = ∑ i, ∑ j, c i * (c j * cov[Z i, Z j; ν]) := by
  have hm : AEMeasurable (fun ω i => Z i ω) ν :=
    AEMeasurable.of_eval fun i => (hZ i).aestronglyMeasurable.aemeasurable
  rw [variance_map L.continuous.aemeasurable hm]
  have : (L ∘ fun ω i => Z i ω) = fun ω => ∑ i, c i * Z i ω := by
    funext ω; simp [hL]
  rw [this, variance_fun_sum fun i => (hZ i).const_mul (c i)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]

lemma gauss_map_eq {I : Type*} [Fintype I] (X : I → Ω → ℝ) (Y : I → Ω' → ℝ)
    (hX : HasGaussianLaw (fun ω i => X i ω) P) (hY : HasGaussianLaw (fun ω i => Y i ω) Q)
    (hX2 : ∀ i, MemLp (X i) 2 P) (hY2 : ∀ i, MemLp (Y i) 2 Q)
    (hX0 : ∀ i, ∫ ω, X i ω ∂P = 0) (hY0 : ∀ i, ∫ ω, Y i ω ∂Q = 0)
    (hc : ∀ i j, cov[X i, X j; P] = cov[Y i, Y j; Q]) :
    P.map (fun ω i => X i ω) = Q.map (fun ω i => Y i ω) := by
  classical
  have := hX.isGaussian_map
  have := hY.isGaussian_map
  apply Measure.ext_of_charFunDual
  ext L
  set c : I → ℝ := fun i => L (fun j => if i = j then 1 else 0) with hcdef
  have hL : ∀ v : I → ℝ, L v = ∑ i, c i * v i := by
    intro v
    have h1 := LinearMap.pi_apply_eq_sum_univ (L : (I → ℝ) →ₗ[ℝ] ℝ) v
    simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq, integral_complex_ofReal,
    integral_complex_ofReal, gauss_integral_lin P L c hL X hX2 hX0,
    gauss_integral_lin Q L c hL Y hY2 hY0, gauss_variance_lin P L c hL X hX2,
    gauss_variance_lin Q L c hL Y hY2]
  simp only [hc]

end D4
