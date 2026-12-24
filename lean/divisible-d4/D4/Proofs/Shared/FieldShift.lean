/-
Stationarity of the lattice field in the space variable: the field shifted by `z` has the same
law as the field.  Both are centred Gaussian, and the covariance depends on `x - y` only.
-/
import D4.PieceDefs
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Process.FiniteDimensionalLaws

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- Centred Gaussian vectors with finitely many coordinates and the same covariances have the
same law. -/
private lemma shared_fieldShift_vector {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : ι → Ω → ℝ}
    (hU : HasGaussianLaw (fun ω i => U i ω) P) (hV : HasGaussianLaw (fun ω i => V i ω) P)
    (mU : ∀ i, MemLp (U i) 2 P) (mV : ∀ i, MemLp (V i) 2 P)
    (cU : ∀ i, ∫ ω, U i ω ∂P = 0) (cV : ∀ i, ∫ ω, V i ω ∂P = 0)
    (hcov : ∀ i j, cov[U i, U j; P] = cov[V i, V j; P]) :
    P.map (fun ω i => U i ω) = P.map (fun ω i => V i ω) := by
  classical
  have := hU.isGaussian_map
  have := hV.isGaussian_map
  have mean : ∀ W : ι → Ω → ℝ, AEMeasurable (fun ω i => W i ω) P →
      (∀ i, MemLp (W i) 2 P) → (∀ i, ∫ ω, W i ω ∂P = 0) →
      ∫ x, id x ∂(P.map (fun ω i => W i ω)) = 0 := by
    intro W mW m2 c
    rw [integral_map mW aestronglyMeasurable_id]
    funext i
    simp only [id_eq, Pi.zero_apply]
    rw [eval_integral (fun j => (m2 j).integrable one_le_two) i]
    exact c i
  have key : ∀ W : ι → Ω → ℝ, AEMeasurable (fun ω i => W i ω) P →
      (∀ i, MemLp (W i) 2 P) → ∀ L₁ L₂ : StrongDual ℝ (ι → ℝ),
      cov[L₁, L₂; P.map (fun ω i => W i ω)] =
        ∑ i, ∑ j, L₁ (Pi.single i 1) * L₂ (Pi.single j 1) * cov[W i, W j; P] := by
    intro W mW m2 L₁ L₂
    have expand : ∀ L : StrongDual ℝ (ι → ℝ),
        (L ∘ fun ω i => W i ω) = fun ω => ∑ i, L (Pi.single i 1) * W i ω := by
      intro L
      funext ω
      have hx : (fun i => W i ω) = ∑ i, W i ω • (Pi.single i (1 : ℝ) : ι → ℝ) := by
        conv_lhs => rw [← Finset.univ_sum_single (fun i => W i ω)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      simp only [Function.comp_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [covariance_map L₁.continuous.aestronglyMeasurable L₂.continuous.aestronglyMeasurable mW,
      expand L₁, expand L₂,
      covariance_fun_sum_fun_sum (fun i => (m2 i).const_mul _) (fun i => (m2 i).const_mul _)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]
    ring
  refine IsGaussian.ext_covarianceBilinDual ?_ ?_
  · rw [mean U hU.aemeasurable mU cU, mean V hV.aemeasurable mV cV]
  · refine ContinuousLinearMap.ext fun L₁ => ContinuousLinearMap.ext fun L₂ => ?_
    rw [covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id,
      covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id,
      key U hU.aemeasurable mU, key V hV.aemeasurable mV]
    simp only [hcov]

/-- The lattice field shifted in space by `z` has the law of the field, as a process. -/
lemma shared_field_shift {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {χ : ℝ → ℝ} {N : ℝ} {h : ℝ → Z4 → Ω → ℝ} {Fl : Z4 → Ω → ℝ}
    (hL : IsLatticeInput χ N P h Fl) (hV : 0 ≤ Vsc χ N) (z : Z4) :
    IdentDistrib (fun ω (p : ℝ × Z4) => h p.1 (p.2 + z) ω)
      (fun ω (p : ℝ × Z4) => h p.1 p.2 ω) P P := by
  have hmem : ∀ (s : ℝ) (x : Z4), MemLp (h s x) 2 P := fun s x =>
    (hL.gaussian.hasGaussianLaw_eval (Sum.inl (s, x))).memLp_two
  have hc : ∀ s : ℝ, max 0 (min s (Vsc χ N)) ∈ Set.Icc 0 (Vsc χ N) := fun s =>
    ⟨le_max_left _ _, max_le hV (min_le_right _ _)⟩
  have hcov : ∀ (s s' : ℝ) (x y : Z4),
      cov[h s x, h s' y; P] =
        covH χ N (max 0 (min s (Vsc χ N))) (max 0 (min s' (Vsc χ N))) x y := by
    intro s s' x y
    have e : ∀ (r : ℝ) (w : Z4), h r w = h (max 0 (min r (Vsc χ N))) w := fun r w =>
      funext fun ω => hL.clamp r w ω
    rw [covariance_eq_sub (hmem s x) (hmem s' y), hL.centred_h, hL.centred_h]
    simp only [mul_zero, sub_zero]
    rw [e s x, e s' y]
    exact hL.cov_h _ (hc s) _ (hc s') x y
  have hG : IsGaussianProcess (fun (p : ℝ × Z4) ω => h p.1 p.2 ω) P :=
    hL.gaussian.comp_right Sum.inl
  have mX : AEMeasurable (fun ω (p : ℝ × Z4) => h p.1 (p.2 + z) ω) P :=
    (Measurable.of_eval fun p => hL.measurable_h _ _).aemeasurable
  have mY : AEMeasurable (fun ω (p : ℝ × Z4) => h p.1 p.2 ω) P :=
    (Measurable.of_eval fun p => hL.measurable_h _ _).aemeasurable
  refine (identDistrib_iff_forall_finset_identDistrib mX mY).2 fun I => ?_
  refine ⟨(Finset.measurable_restrict I).comp_aemeasurable mX,
    (Finset.measurable_restrict I).comp_aemeasurable mY, ?_⟩
  have h1 : HasGaussianLaw (fun ω (i : I) => h (i : ℝ × Z4).1 ((i : ℝ × Z4).2 + z) ω) P :=
    (hG.comp_right fun p : ℝ × Z4 => (p.1, p.2 + z)).hasGaussianLaw I
  have h2 : HasGaussianLaw (fun ω (i : I) => h (i : ℝ × Z4).1 (i : ℝ × Z4).2 ω) P :=
    hG.hasGaussianLaw I
  refine shared_fieldShift_vector (U := fun (i : I) ω => h (i : ℝ × Z4).1 ((i : ℝ × Z4).2 + z) ω)
    (V := fun (i : I) ω => h (i : ℝ × Z4).1 (i : ℝ × Z4).2 ω) h1 h2
    (fun i => hmem _ _) (fun i => hmem _ _) (fun i => hL.centred_h _ _)
    (fun i => hL.centred_h _ _) fun i j => ?_
  rw [hcov, hcov]
  unfold covH
  rw [add_sub_add_right_eq_sub]

end D4
