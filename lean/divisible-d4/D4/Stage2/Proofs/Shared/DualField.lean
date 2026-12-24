/- The lattice field in `H^{-s}(U)` as an integral, and the map `Z ↦ Z^ω` (l.1931). -/
import D4.Stage2.Large

open MeasureTheory
open LatticeProb.Sobolev Sandpile.Continuum

namespace D4

variable {s : ℝ} (hs : 0 ≤ s) {U : Set E4} (hUb : Bornology.IsBounded U) (hUm : MeasurableSet U)

/-- The lattice field, evaluated anywhere in `H_0^s(U)`, is an integral over `U`. -/
theorem latticeDomainDual_apply_eq_integral (R : ℝ) (f : Z4 → ℝ) (u : domainSobolevZero hs U) :
    latticeDomainDual hs hUb hUm R f u =
      ∫ x in U, embed R f x * (domainL2 hs U (u : domainSobolev hs U) : E4 → ℝ) x := by
  unfold latticeDomainDual
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.mul_apply']
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_embed_restrict hUb hUm R f)] with x hx
  rw [hx]

include hUb hUm in
private lemma DualField_integrable (R : ℝ) (f : Z4 → ℝ) (u : domainSobolevZero hs U) :
    Integrable (fun x => embed R f x * (domainL2 hs U (u : domainSobolev hs U) : E4 → ℝ) x)
      (volume.restrict U) :=
  (memLp_embed_restrict hUb hUm R f).integrable_mul (Lp.memLp _)

/-- The functional `u ↦ ∫_U u` on `H_0^s(U)`. -/
noncomputable def domainIntegral : domainSobolevZero hs U →L[ℝ] ℝ :=
  latticeDomainDual hs hUb hUm 1 fun _ => 1

theorem domainIntegral_test (φ : testFnSubmodule U) :
    domainIntegral hs hUb hUm (domainTestMapZero hs U φ) = ∫ x in U, φ.1 x := by
  unfold domainIntegral
  rw [latticeDomainDual_apply_eq_integral]
  refine integral_congr_ae ?_
  have h : (domainL2 hs U ((domainTestMapZero hs U φ : domainSobolevZero hs U) :
      domainSobolev hs U) : E4 → ℝ) =ᵐ[volume.restrict U] φ.1 := domainL2_test_ae hs U φ
  filter_upwards [h] with x hx
  rw [hx]
  simp [embed]

/-- A constant field is a multiple of `u ↦ ∫_U u`. -/
theorem latticeDomainDual_const (R c : ℝ) :
    latticeDomainDual hs hUb hUm R (fun _ => c) = c • domainIntegral hs hUb hUm := by
  ext u
  unfold domainIntegral
  simp only [smul_apply, smul_eq_mul, latticeDomainDual_apply_eq_integral]
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [embed])

theorem latticeDomainDual_add (R : ℝ) (f g : Z4 → ℝ) :
    latticeDomainDual hs hUb hUm R (fun x => f x + g x) =
      latticeDomainDual hs hUb hUm R f + latticeDomainDual hs hUb hUm R g := by
  ext u
  simp only [add_apply, latticeDomainDual_apply_eq_integral]
  rw [← integral_add (DualField_integrable hs hUb hUm R f u)
    (DualField_integrable hs hUb hUm R g u)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    simp only [embed, add_mul])

theorem latticeDomainDual_sub (R : ℝ) (f g : Z4 → ℝ) :
    latticeDomainDual hs hUb hUm R (fun x => f x - g x) =
      latticeDomainDual hs hUb hUm R f - latticeDomainDual hs hUb hUm R g := by
  ext u
  simp only [sub_apply, latticeDomainDual_apply_eq_integral]
  rw [← integral_sub (DualField_integrable hs hUb hUm R f u)
    (DualField_integrable hs hUb hUm R g u)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    simp only [embed, sub_mul])

/-- The norm of the lattice field is at most its `L²(U)` norm. -/
theorem norm_latticeDomainDual_sq_le (R : ℝ) (f : Z4 → ℝ) :
    ‖latticeDomainDual hs hUb hUm R f‖ ^ 2 ≤ ∫ x in U, embed R f x ^ 2 := by
  set g := (memLp_embed_restrict hUb hUm R f).toLp (embed R f) with hg
  have h1 : ‖latticeDomainDual hs hUb hUm R f‖ ≤ ‖g‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun u => ?_
    have e : latticeDomainDual hs hUb hUm R f u =
        inner ℝ g (domainL2 hs U (u : domainSobolev hs U)) := by
      rw [latticeDomainDual_apply_eq_integral, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_embed_restrict hUb hUm R f)] with x hx
      rw [hg, hx, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [e]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg g))
    exact (norm_domainL2_le hs U _).trans (le_of_eq rfl)
  have h2 : ‖g‖ ^ 2 = ∫ x in U, embed R f x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_embed_restrict hUb hUm R f)] with x hx
    rw [hg, hx, RCLike.inner_apply, conj_trivial, pow_two]
  rw [← h2]
  exact pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg _) h1 2

/-- `Z ↦ Z(· - (∫_U ·) w)`. -/
noncomputable def omegaProj (w : testFnSubmodule U) :
    (domainSobolevZero hs U →L[ℝ] ℝ) →L[ℝ] (domainSobolevZero hs U →L[ℝ] ℝ) :=
  ContinuousLinearMap.id ℝ _ -
    (ContinuousLinearMap.apply ℝ ℝ (domainTestMapZero hs U w)).smulRight
      (domainIntegral hs hUb hUm)

theorem omegaProj_apply (w : testFnSubmodule U) (Z : domainSobolevZero hs U →L[ℝ] ℝ) :
    omegaProj hs hUb hUm w Z =
      Z - Z (domainTestMapZero hs U w) • domainIntegral hs hUb hUm := rfl

theorem isOmegaProj_omegaProj (w : testFnSubmodule U) :
    IsOmegaProj hs U w (omegaProj hs hUb hUm w) := by
  intro Z φ
  rw [omegaProj_apply, sub_apply, smul_apply,
    domainIntegral_test, smul_eq_mul, map_sub, map_smul, smul_eq_mul, mul_comm]

/-- There is only one such map. -/
theorem IsOmegaProj.eq_omegaProj {w : testFnSubmodule U}
    {proj : (domainSobolevZero hs U →L[ℝ] ℝ) →L[ℝ] (domainSobolevZero hs U →L[ℝ] ℝ)}
    (h : IsOmegaProj hs U w proj) : proj = omegaProj hs hUb hUm w := by
  refine ContinuousLinearMap.ext fun Z => ?_
  refine DFunLike.coe_injective ?_
  refine (domainTestMapZero_denseRange hs U).equalizer (proj Z).continuous
    (omegaProj hs hUb hUm w Z).continuous (funext fun φ => ?_)
  exact (h Z φ).trans (isOmegaProj_omegaProj hs hUb hUm w Z φ).symm

/-- The map kills constant fields when `∫_U w = 1`. -/
theorem omegaProj_const {w : testFnSubmodule U} (hw : ∫ x in U, w.1 x = 1) (R c : ℝ) :
    omegaProj hs hUb hUm w (latticeDomainDual hs hUb hUm R fun _ => c) = 0 := by
  rw [latticeDomainDual_const, map_smul, omegaProj_apply, domainIntegral_test, hw, one_smul,
    sub_self, smul_zero]

end D4
