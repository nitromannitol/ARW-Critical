-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
import D4.Pieces.Removal
import Sandpile.Continuum.DomainSobolev.Lattice
import Sandpile.Continuum.DomainSobolev.DualCompactness
import Sandpile.External.HeatKernelBoundsProved
import Sandpile.Support.TightD4Covariance
import Sandpile.Support.TightFloorComparison
import Sandpile.Support.LinStationary
import LatticeProb.Prob.TotalVariationAndPhaseConvergence.NegSobolevTightness
import LatticeProb.Analysis.Sobolev.RellichJetNets
import LatticeProb.Analysis.Sobolev.ConvolutionJetsIntegrable
import LatticeProb.Analysis.Sobolev.RellichMollificationClosed

/-!
# Gluing on one domain (text l.1525-1532)

The centred odometer is tight in `H^{-s}(U)` and its tested values converge; hence it
converges, and the limit can be realised on the given probability space.  No
regularity of `∂U` is used: the norm in `H^{-s}(U)` of a functional given by a function
`g` supported in `U` is at most the global norm of `g`.
-/

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap FourierTransform ComplexInnerProductSpace
  Convolution Pointwise

namespace D4

/-! ### The norm of a functional given by a function -/

private theorem R15_pairing {s : ℝ} (hs : 0 ≤ s) {g : E4 → ℝ} (hg1 : Integrable g)
    (hg2 : MemLp g 2 volume) (hfin : sobolevNormSq 4 (-s) g < ⊤)
    (v : Lp ℂ 2 (volume : Measure E4)) :
    |∫ x, g x * (physicalL2 4 hs v x).re|
      ≤ Real.sqrt (sobolevNormSq 4 (-s) g).toReal * ‖v‖ := by
  obtain ⟨a, ha, han⟩ := exists_weightedFourier_L2 (-s) hg1 hfin
  have hG : MemLp (fun x => (g x : ℂ)) 2 volume := hg2.ofReal
  set G := hG.toLp (fun x => (g x : ℂ)) with hGdef
  obtain ⟨w, hw, hwv⟩ : ∃ w : Lp ℂ ∞ (volume : Measure E4),
      (w =ᵐ[volume] fun ξ => (sobolevWeight (-s / 2) ξ : ℂ)) ∧
      physicalL2 4 hs v = (Lp.fourierTransformₗᵢ E4 ℂ).symm
        ((ContinuousLinearMap.mul ℂ ℂ).holder 2 w v) :=
    ⟨_, MemLp.coeFn_toLp _, rfl⟩
  have hF : (𝓕 (physicalL2 4 hs v) : Lp ℂ 2 (volume : Measure E4))
      = (ContinuousLinearMap.mul ℂ ℂ).holder 2 w v := by
    rw [hwv]
    exact (Lp.fourierTransformₗᵢ E4 ℂ).apply_symm_apply _
  have key : ⟪G, physicalL2 4 hs v⟫ = ⟪a, v⟫ := by
    rw [← Lp.inner_fourier_eq, hF, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [fourier_toLp_ae_eq hG hg1.ofReal,
      (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := (2 : ℝ≥0∞)) w v, hw, ha]
      with ξ h1 h2 h3 h4
    have hsqrt : Real.sqrt (sobolevWeight (-s) ξ) = sobolevWeight (-s / 2) ξ := by
      unfold sobolevWeight
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      ring_nf
    rw [h1, h2, h4, hsqrt]
    simp only [RCLike.inner_apply, ContinuousLinearMap.mul_apply', h3, map_mul,
      Complex.conj_ofReal]
    ring
  have hre : ∫ x, g x * (physicalL2 4 hs v x).re = (⟪G, physicalL2 4 hs v⟫).re := by
    rw [L2.inner_def]
    have h := integral_re (𝕜 := ℂ) (L2.integrable_inner (𝕜 := ℂ) G (physicalL2 4 hs v))
    simp only [RCLike.re_to_complex] at h
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [hG.coeFn_toLp] with x hx
    rw [hx]
    simp only [RCLike.inner_apply, Complex.conj_ofReal, Complex.re_mul_ofReal]
    ring
  have hnorm : ‖a‖ = Real.sqrt (sobolevNormSq 4 (-s) g).toReal := by
    rw [← han, Real.sqrt_sq (norm_nonneg _)]
  rw [hre, key, ← hnorm]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

private theorem R15_norm_le {s : ℝ} (hs : 0 ≤ s) {U : Set E4} (hU : MeasurableSet U)
    {g : E4 → ℝ} (hg1 : Integrable g) (hg2 : MemLp g 2 volume)
    (hfin : sobolevNormSq 4 (-s) g < ⊤) (hsupp : ∀ x, x ∉ U → g x = 0)
    (Γ : domainSobolevZero hs U →L[ℝ] ℝ)
    (hΓ : ∀ φ : testFnSubmodule U, Γ (domainTestMapZero hs U φ) = ∫ x, g x * φ.1 x) :
    ‖Γ‖ ≤ Real.sqrt (sobolevNormSq 4 (-s) g).toReal := by
  set C := Real.sqrt (sobolevNormSq 4 (-s) g).toReal with hC
  have hC0 : 0 ≤ C := Real.sqrt_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun u => ?_
  refine (domainTestMapZero_denseRange hs U).induction_on u ?_ ?_
  · exact isClosed_le Γ.continuous.norm (continuous_const.mul continuous_norm)
  intro φ
  rw [Real.norm_eq_abs, hΓ]
  have hn : ‖domainTestMapZero hs U φ‖
      = ‖domainQuotientMap hs U (realWeightedFourierTestMap hs U φ)‖ := rfl
  rw [hn]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hδ : 0 < ε / (C + 1) := div_pos hε (by linarith)
  obtain ⟨w, hw, hwn⟩ :=
    exists_domainQuotientMap_norm_lt hs U (realWeightedFourierTestMap hs U φ) hδ
  have hint : ∫ x, g x * φ.1 x = ∫ x, g x * (physicalL2 4 hs w.1 x).re := by
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' hU).1 hw, realPhysical_test_ae hs U φ] with x h1 h2
    by_cases hx : x ∈ U
    · rw [← h1 hx, h2]
    · simp [hsupp x hx]
  rw [hint]
  refine (R15_pairing hs hg1 hg2 hfin w.1).trans ?_
  rw [← hC]
  have hcε : C * (ε / (C + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  calc C * ‖w.1‖ = C * ‖w‖ := rfl
    _ ≤ C * (‖domainQuotientMap hs U (realWeightedFourierTestMap hs U φ)‖ + ε / (C + 1)) :=
        mul_le_mul_of_nonneg_left hwn.le hC0
    _ ≤ _ := by
        rw [mul_add]
        linarith

/-! ### A mollifier with a bound on its Fourier multiplier -/

private theorem R15_kernel_le (ρ : E4 → ℝ)
    (hi : Integrable ρ) (hm : ∫ y, ρ y = 1) (hp : ∀ y, 0 ≤ ρ y) (ξ : E4)
    {c : ℝ} (hc : ∀ y, ρ y ≠ 0 → ‖(1 : ℂ) - (Real.fourierChar (-inner ℝ y ξ) : ℂ)‖ ≤ c) :
    ‖1 - 𝓕 (fun y => (ρ y : ℂ)) ξ‖ ≤ c := by
  have hchar : Integrable (fun y : E4 => Real.fourierChar (-inner ℝ y ξ) • (ρ y : ℂ)) :=
    (Real.fourierIntegral_convergent_iff ξ).mpr hi.ofReal
  have hone : (∫ y : E4, (ρ y : ℂ)) = 1 := by
    rw [_root_.integral_complex_ofReal, hm]
    norm_num
  have heq : 1 - 𝓕 (fun y => (ρ y : ℂ)) ξ
      = ∫ y : E4, (ρ y : ℂ) * (1 - (Real.fourierChar (-inner ℝ y ξ) : ℂ)) := by
    calc
      1 - 𝓕 (fun y => (ρ y : ℂ)) ξ =
          (∫ y : E4, (ρ y : ℂ)) - 𝓕 (fun y => (ρ y : ℂ)) ξ := by rw [hone]
      _ = ∫ y : E4, (ρ y : ℂ) - Real.fourierChar (-inner ℝ y ξ) • (ρ y : ℂ) :=
        (congrArg (fun z => (∫ y : E4, (ρ y : ℂ)) - z)
          (Real.fourier_eq (fun y => (ρ y : ℂ)) ξ)).trans
          (integral_sub hi.ofReal hchar).symm
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun y => by
        simp only [Circle.smul_def, smul_eq_mul]
        ring)
  rw [heq]
  have hbound : ∀ y : E4,
      ‖(ρ y : ℂ) * (1 - (Real.fourierChar (-inner ℝ y ξ) : ℂ))‖ ≤ ρ y * c := by
    intro y
    by_cases hz : ρ y = 0
    · simp [hz]
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp y)]
      exact mul_le_mul_of_nonneg_left (hc y hz) (hp y)
  calc ‖∫ y : E4, (ρ y : ℂ) * (1 - (Real.fourierChar (-inner ℝ y ξ) : ℂ))‖
      ≤ ∫ y : E4, ρ y * c := norm_integral_le_of_norm_le (hi.mul_const c)
          (Filter.Eventually.of_forall hbound)
    _ = c := by rw [integral_mul_const, hm, one_mul]

private theorem R15_mollifier {s₀ s : ℝ} (hss : s₀ < s) (η : ℝ) (hη : 0 < η) :
    ∃ ρ : E4 → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ ∧ HasCompactSupport ρ ∧
      (∫ y, ρ y = 1) ∧ (∀ y, 0 ≤ ρ y) ∧
      ∀ ξ : E4, ‖1 - 𝓕 (fun y => (ρ y : ℂ)) ξ‖ ^ 2
        * (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s₀ - s) ≤ η := by
  have hev : ∀ᶠ R : ℝ in atTop,
      (1 + (2 * Real.pi * R) ^ 2) ^ (s₀ - s) < η / 4 :=
    (tendsto_weight_atTop_zero hss).eventually (Iio_mem_nhds (by positivity))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R₀, hR₀⟩ := hev
  let R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hratio : (1 + (2 * Real.pi * R) ^ 2) ^ (s₀ - s) ≤ η / 4 :=
    (hR₀ R (le_max_left _ _)).le
  let δ : ℝ := min (1 / (2 * Real.pi * R)) (Real.sqrt η / (4 * Real.pi * R))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  let b : ContDiffBump (0 : E4) := ⟨δ / 2, δ, by positivity, by linarith⟩
  let ρ : E4 → ℝ := b.normed volume
  have hi : Integrable ρ := b.integrable_normed
  have hm : ∫ y, ρ y = 1 := b.integral_normed
  have hp : ∀ y, 0 ≤ ρ y := fun y => b.nonneg_normed y
  have hphase : 2 * Real.pi * R * δ ≤ 1 := by
    have hd := (le_div_iff₀ (by positivity : 0 < 2 * Real.pi * R)).mp
      (min_le_left (1 / (2 * Real.pi * R)) (Real.sqrt η / (4 * Real.pi * R)))
    nlinarith
  have hsmall : 4 * Real.pi * R * δ ≤ Real.sqrt η := by
    have hd := (le_div_iff₀ (by positivity : 0 < 4 * Real.pi * R)).mp
      (min_le_right (1 / (2 * Real.pi * R)) (Real.sqrt η / (4 * Real.pi * R)))
    nlinarith
  have hcoef : (4 * Real.pi * R * δ) ^ 2 ≤ η := by
    have hsqrt := Real.sq_sqrt hη.le
    have hnonneg : 0 ≤ 4 * Real.pi * R * δ := by positivity
    nlinarith [Real.sqrt_nonneg η]
  have hall : ∀ ξ : E4, ‖1 - 𝓕 (fun y => (ρ y : ℂ)) ξ‖ ≤ 2 := by
    intro ξ
    refine R15_kernel_le ρ hi hm hp ξ ?_
    intro y _
    rw [norm_sub_rev]
    exact norm_fourierChar_sub_one_le_two _
  have hlow : ∀ ξ : E4, ‖ξ‖ ≤ R →
      ‖1 - 𝓕 (fun y => (ρ y : ℂ)) ξ‖ ≤ 4 * Real.pi * R * δ := by
    intro ξ hξ
    refine R15_kernel_le ρ hi hm hp ξ ?_
    intro y hy
    have hyball : y ∈ Metric.ball (0 : E4) δ := by
      have hyS : y ∈ Function.support ρ := hy
      rwa [b.support_normed_eq] at hyS
    have hynorm : ‖y‖ ≤ δ := by
      rw [Metric.mem_ball, dist_zero_right] at hyball
      exact hyball.le
    have hinner : |inner ℝ y ξ| ≤ R * δ := by
      calc |inner ℝ y ξ| ≤ ‖y‖ * ‖ξ‖ := abs_real_inner_le_norm y ξ
        _ ≤ δ * R := mul_le_mul hynorm hξ (norm_nonneg ξ) hδ.le
        _ = R * δ := mul_comm _ _
    have hph : 2 * Real.pi * |-inner ℝ y ξ| ≤ 1 := by
      rw [abs_neg]
      exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans
        (by simpa only [mul_assoc] using hphase)
    rw [norm_sub_rev]
    refine (norm_fourierChar_sub_one_le hph).trans ?_
    rw [abs_neg]
    calc 4 * Real.pi * |inner ℝ y ξ| ≤ 4 * Real.pi * (R * δ) := by gcongr
      _ = 4 * Real.pi * R * δ := by ring
  refine ⟨ρ, b.contDiff_normed, b.hasCompactSupport_normed, hm, hp, fun ξ => ?_⟩
  have hwpos : 0 ≤ (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s₀ - s) := by positivity
  by_cases hξ : ‖ξ‖ ≤ R
  · have hwle : (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s₀ - s) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg (2 * Real.pi * ‖ξ‖)])
        (by linarith)
    have hsquare : ‖1 - 𝓕 (fun y => (ρ y : ℂ)) ξ‖ ^ 2 ≤ (4 * Real.pi * R * δ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hlow ξ hξ) 2
    calc ‖1 - 𝓕 (fun y => (ρ y : ℂ)) ξ‖ ^ 2 * (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s₀ - s)
        ≤ (4 * Real.pi * R * δ) ^ 2 * 1 := mul_le_mul hsquare hwle hwpos (sq_nonneg _)
      _ ≤ η := by simpa using hcoef
  · have hnorm : R ≤ ‖ξ‖ := (not_le.mp hξ).le
    have hb : 1 + (2 * Real.pi * R) ^ 2 ≤ 1 + (2 * Real.pi * ‖ξ‖) ^ 2 := by
      have hmul : 2 * Real.pi * R ≤ 2 * Real.pi * ‖ξ‖ := by gcongr
      exact add_le_add_right (pow_le_pow_left₀ (by positivity) hmul 2) 1
    have hwle : (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s₀ - s) ≤ η / 4 :=
      (Real.rpow_le_rpow_of_nonpos (by positivity) hb (by linarith)).trans hratio
    have hsquare : ‖1 - 𝓕 (fun y => (ρ y : ℂ)) ξ‖ ^ 2 ≤ 4 := by
      nlinarith [hall ξ, norm_nonneg (1 - 𝓕 (fun y => (ρ y : ℂ)) ξ)]
    calc ‖1 - 𝓕 (fun y => (ρ y : ℂ)) ξ‖ ^ 2 * (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s₀ - s)
        ≤ 4 * (η / 4) := mul_le_mul hsquare hwle hwpos (by norm_num)
      _ = η := by ring

/-! ### Compactness of the functionals with a bounded weaker norm -/

/-- Integrable square-integrable functions, zero outside `U`, of bounded `H^{-t}` norm. -/
private def R15_class (U : Set E4) (t r : ℝ) : Set (E4 → ℝ) :=
  {g | Integrable g ∧ MemLp g 2 volume ∧ (∀ x, x ∉ U → g x = 0) ∧
    sobolevNormSq 4 (-t) g ≤ ENNReal.ofReal r}

private theorem R15_compact {s t : ℝ} (hs : 0 ≤ s) (hts : t < s) {U : Set E4}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (r : ℝ) (hr : 0 ≤ r) :
    TotallyBounded {Γ : domainSobolevZero hs U →L[ℝ] ℝ |
      ∃ g ∈ R15_class U t r,
        ∀ φ : testFnSubmodule U, Γ (domainTestMapZero hs U φ) = ∫ x, g x * φ.1 x} := by
  refine (@Metric.totallyBounded_iff _ ContinuousLinearMap.toPseudoMetricSpace _).2 ?_
  intro ε hε
  -- the two errors
  set η : ℝ := (ε / 4) ^ 2 / (r + 1) with hηdef
  have hη : 0 < η := div_pos (by positivity) (by linarith)
  have hηr : η * r ≤ (ε / 4) ^ 2 := by
    rw [hηdef, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg (ε / 4)]
  obtain ⟨ρ, hρsm, hρcs, hρ1, hρ0, hmult⟩ := R15_mollifier (s₀ := -s) (s := -t)
    (by linarith) η hη
  have hρi : Integrable ρ := hρsm.continuous.integrable_of_hasCompactSupport hρcs
  have hρF : ∀ ξ : E4, ‖𝓕 (fun y => (ρ y : ℂ)) ξ‖ ≤ 1 := by
    intro ξ
    have h : ‖𝓕 (fun y => (ρ y : ℂ)) ξ‖ ≤ ∫ y, ‖(ρ y : ℂ)‖ := by
      rw [Real.fourier_eq]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
        simp only [Circle.norm_smul])
    refine h.trans (le_of_eq ?_)
    rw [← hρ1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hρ0 y)])
  -- facts on a mollified member
  set K₀ : Set E4 := closure U with hK₀
  have hK₀c : IsCompact K₀ := hUb.isCompact_closure
  set K : Set E4 := tsupport ρ + K₀ with hKdef
  have hKc : IsCompact K := hρcs.isCompact.add hK₀c
  have hsupp₀ : ∀ g ∈ R15_class U t r, tsupport g ⊆ K₀ := by
    intro g hg
    refine closure_mono fun x hx => ?_
    by_contra h
    exact hx (hg.2.2.1 x h)
  have hsm : ∀ g ∈ R15_class U t r, ContDiff ℝ (⊤ : ℕ∞) (convReal g ρ) := fun g hg =>
    contDiff_convReal hg.1.locallyIntegrable hρsm hρcs
  have htsupp : ∀ g ∈ R15_class U t r, tsupport (convReal g ρ) ⊆ K := fun g hg =>
    tsupport_convReal_subset_add hK₀c (hsupp₀ g hg) hρcs
  have hcs : ∀ g ∈ R15_class U t r, HasCompactSupport (convReal g ρ) := fun g hg =>
    HasCompactSupport.of_support_subset_isCompact hKc
      ((subset_tsupport _).trans (htsupp g hg))
  have hci : ∀ g ∈ R15_class U t r, Integrable (convReal g ρ) := fun g hg =>
    (hsm g hg).continuous.integrable_of_hasCompactSupport (hcs g hg)
  have hc2 : ∀ g ∈ R15_class U t r, MemLp (convReal g ρ) 2 volume := fun g hg =>
    (hsm g hg).continuous.memLp_of_hasCompactSupport (hcs g hg)
  -- finite net of the mollified members
  set P : (E4 → ℝ) → (domainSobolevZero hs U →L[ℝ] ℝ) → Prop := fun f Γ =>
    ∃ h ∈ R15_class U t r, (∀ φ : testFnSubmodule U,
      Γ (domainTestMapZero hs U φ) = ∫ x, h x * φ.1 x) ∧ convReal h ρ = f with hP
  set W : Set (E4 → ℝ) := {f | ∃ Γ, P f Γ} with hW
  have hjets : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ W, ∀ k ≤ m, ∀ x,
      ‖iteratedFDeriv ℝ k f x‖ ≤ C := by
    intro m
    obtain ⟨B, hB, hb⟩ :=
      exists_convReal_uniform_jets_of_integrable hK₀c hρsm hρcs (-t) hr m
    refine ⟨B, hB.le, ?_⟩
    rintro f ⟨Γ, g, hg, -, rfl⟩ k hk x
    exact hb g hg.1 (hsupp₀ g hg) hg.2.2.2 k hk x
  obtain ⟨T, hTW, hTf, hnet⟩ := exists_finite_sobolev_net_of_uniform_jets hKc W
    (by
      rintro f ⟨Γ, g, hg, -, rfl⟩
      exact hsm g hg)
    (by
      rintro f ⟨Γ, g, hg, -, rfl⟩
      exact htsupp g hg)
    hjets (-s) (η := (ε / 4) ^ 2) (by positivity)
  have hpick : ∀ f ∈ T, ∃ Γ, P f Γ := fun f hf => hTW hf
  choose! Γc hΓc using hpick
  refine ⟨Γc '' T, hTf.image _, ?_⟩
  rintro Γ ⟨g, hg, hΓ⟩
  obtain ⟨f, hfT, hfnet⟩ := hnet (convReal g ρ) ⟨Γ, g, hg, hΓ, rfl⟩
  obtain ⟨h, hh, hhΓ, rfl⟩ := hΓc f hfT
  refine Set.mem_biUnion (Set.mem_image_of_mem Γc hfT) ?_
  rw [Metric.mem_ball, dist_eq_norm]
  -- the mollification error
  have hmoll : ∀ g ∈ R15_class U t r,
      sobolevNormSq 4 (-s) (fun x => g x - convReal g ρ x)
        ≤ ENNReal.ofReal ((ε / 4) ^ 2) := by
    intro g hg
    have hfour : ∀ ξ : E4, 𝓕 (fun x => ((g x - convReal g ρ x : ℝ) : ℂ)) ξ
        = 𝓕 (fun x => (g x : ℂ)) ξ * (1 - 𝓕 (fun y => (ρ y : ℂ)) ξ) := by
      intro ξ
      have hsub : 𝓕 (fun x => ((g x - convReal g ρ x : ℝ) : ℂ)) ξ
          = 𝓕 (fun x => (g x : ℂ)) ξ - 𝓕 (fun x => (convReal g ρ x : ℂ)) ξ := by
        have i1 : Integrable (fun x : E4 => Real.fourierChar (-inner ℝ x ξ) • (g x : ℂ)) :=
          (Real.fourierIntegral_convergent_iff ξ).mpr hg.1.ofReal
        have i2 : Integrable
            (fun x : E4 => Real.fourierChar (-inner ℝ x ξ) • (convReal g ρ x : ℂ)) :=
          (Real.fourierIntegral_convergent_iff ξ).mpr (hci g hg).ofReal
        rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_sub i1 i2]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
          simp only [Complex.ofReal_sub, smul_sub])
      rw [hsub, fourier_lift_convReal hg.1 hρi, Pi.mul_apply]
      ring
    have h1 : sobolevNormSq 4 (-s) (fun x => g x - convReal g ρ x)
        ≤ ENNReal.ofReal η * sobolevNormSq 4 (-t) g := by
      unfold sobolevNormSq
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun ξ => ?_
      rw [← ENNReal.ofReal_mul hη.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpos : (0 : ℝ) < 1 + (2 * Real.pi * ‖ξ‖) ^ 2 := by positivity
      have hsplit : (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (-s)
          = (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (-t)
            * (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (-s - -t) := by
        rw [← Real.rpow_add hpos]
        ring_nf
      rw [hfour, norm_mul, hsplit]
      have := mul_le_mul_of_nonneg_left (hmult ξ)
        (mul_nonneg (Real.rpow_nonneg hpos.le (-t))
          (sq_nonneg ‖𝓕 (fun x => (g x : ℂ)) ξ‖))
      nlinarith [this]
    refine h1.trans ((mul_le_mul' le_rfl hg.2.2.2).trans ?_)
    rw [← ENNReal.ofReal_mul hη.le]
    exact ENNReal.ofReal_le_ofReal hηr
  have hdiff : sobolevNormSq 4 (-s) (fun x => g x - h x)
      ≤ ENNReal.ofReal (10 * (ε / 4) ^ 2) := by
    set a : E4 → ℝ := fun x => g x - convReal g ρ x with ha
    set b : E4 → ℝ := fun x => convReal g ρ x - convReal h ρ x with hb
    set c : E4 → ℝ := fun x => -1 * (h x - convReal h ρ x) with hc
    have ia : Integrable a := hg.1.sub (hci g hg)
    have ib : Integrable b := (hci g hg).sub (hci h hh)
    have ic : Integrable c := (hh.1.sub (hci h hh)).const_mul _
    have hsum : (fun x => g x - h x) = fun x => a x + (b x + c x) := by
      funext x
      simp only [ha, hb, hc]
      ring
    have hcn : sobolevNormSq 4 (-s) c ≤ ENNReal.ofReal ((ε / 4) ^ 2) := by
      rw [hc, sobolevNormSq_const_mul]
      simpa using hmoll h hh
    have h1 := sobolevNormSq_add_le 4 (-s) a (fun x => b x + c x) ia.ofReal (ib.add ic).ofReal
    have h2 := sobolevNormSq_add_le 4 (-s) b c ib.ofReal ic.ofReal
    have hδ : (0 : ℝ) ≤ (ε / 4) ^ 2 := sq_nonneg _
    rw [hsum]
    refine h1.trans ((add_le_add (mul_le_mul' le_rfl (hmoll g hg))
      (mul_le_mul' le_rfl (h2.trans (add_le_add (mul_le_mul' le_rfl hfnet)
        (mul_le_mul' le_rfl hcn))))).trans (le_of_eq ?_))
    rw [show (10 : ℝ) * (ε / 4) ^ 2 = 2 * (ε / 4) ^ 2 +
        2 * (2 * (ε / 4) ^ 2 + 2 * (ε / 4) ^ 2) by ring,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hfin : sobolevNormSq 4 (-s) (fun x => g x - h x) < ⊤ :=
    hdiff.trans_lt ENNReal.ofReal_lt_top
  have hpairint : ∀ {f : E4 → ℝ}, MemLp f 2 volume → ∀ φ : testFnSubmodule U,
      Integrable (fun x => f x * φ.1 x) := fun hf φ =>
    hf.integrable_mul (φ.property.1.continuous.memLp_of_hasCompactSupport
      φ.property.2.1 : MemLp φ.1 2 volume)
  have hn := R15_norm_le hs hUo.measurableSet (g := fun x => g x - h x) (hg.1.sub hh.1)
    (hg.2.1.sub hh.2.1) hfin (fun x hx => by rw [hg.2.2.1 x hx, hh.2.2.1 x hx, sub_zero])
    (Γ - Γc (convReal h ρ)) (fun φ => by
      rw [_root_.sub_apply, hΓ φ, hhΓ φ,
        ← integral_sub (hpairint hg.2.1 φ) (hpairint hh.2.1 φ)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
        show g x * φ.1 x - h x * φ.1 x = (g x - h x) * φ.1 x
        ring))
  refine hn.trans_lt ?_
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiff
  rw [ENNReal.toReal_ofReal (by positivity)] at htr
  refine (Real.sqrt_le_sqrt htr).trans_lt ?_
  rw [Real.sqrt_lt' hε]
  nlinarith [sq_pos_of_pos hε]

/-! ### The energy of the centred odometer -/

private theorem R15_energy {Ω : Type*} [MeasurableSpace Ω] {U : Set E4} (hUm : MeasurableSet U)
    (hUb : Bornology.IsBounded U) (β K : ℝ) (hβ : 0 < β) (hβ4 : β < 4) (s : ℝ) (hs : β / 2 < s)
    (P : Measure Ω) [IsProbabilityMeasure P] (u : ℝ → Ω → E4 → ℝ)
    (hint : ∀ R : ℝ, 1 ≤ R → ∀ ω, Integrable (fun y => U.indicator (fun _ => (1 : ℝ)) y * u R ω y))
    (hjoint : ∀ R : ℝ, 1 ≤ R →
      AEStronglyMeasurable (fun p : Ω × E4 => u R p.1 p.2) (P.prod volume))
    (hLp : ∀ R : ℝ, 1 ≤ R → ∀ y : E4, MemLp (fun ω => u R ω y) 2 P)
    (hmean : ∀ R : ℝ, 1 ≤ R → ∀ y : E4, ∫ ω, u R ω y ∂P = 0)
    (hcov : ∀ R : ℝ, 1 ≤ R → ∀ y y' : E4,
      |covariance (fun ω => u R ω y) (fun ω => u R ω y') P| ≤
        K * (1 + R * ‖y - y'‖) ^ (-β)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ R : ℝ, 1 ≤ R →
      ∫⁻ ω, fourierNegEnergy 4 s
        (fun x => R ^ (β / 2) * (U.indicator (fun _ => (1 : ℝ)) x * u R ω x)) ∂P ≤ C := by
  set χ : E4 → ℝ := U.indicator (fun _ => (1 : ℝ)) with hχ
  have hK : 0 ≤ K := by
    have h := hcov 1 (le_refl 1) (0 : E4) 0
    simp only [sub_self, norm_zero, mul_zero, add_zero, Real.one_rpow, mul_one] at h
    exact (abs_nonneg _).trans h
  have hgm : StronglyMeasurable χ := stronglyMeasurable_const.indicator hUm
  have hg : Integrable χ :=
    (integrableOn_const (hs := hUb.measure_lt_top.ne)).integrable_indicator hUm
  have hgB (x : E4) : |χ x| ≤ 1 := by
    rw [hχ]
    by_cases hx : x ∈ U <;> simp [hx]
  have hg0 : 0 ≤ ∫ y, |χ y| := integral_nonneg fun y => abs_nonneg _
  have hs0 : 0 < s := by linarith
  have hsa : 0 < s - β / 2 := by linarith
  have hβd : β < ((4 : ℕ) : ℝ) := by exact_mod_cast hβ4
  obtain ⟨C, hC, hheat⟩ := expected_heatEnergy_bound (P := P) 4 β hβ hβd hgm hg hgB hK
  let M : ℝ := K * (1 * C * ∫ y, |χ y|)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨ENNReal.ofReal (M * Real.Gamma (s - β / 2) / Real.Gamma s), ENNReal.ofReal_ne_top, ?_⟩
  intro R hR
  have hR0 : 0 < R := by linarith
  have hdiag (y : E4) : |covariance (fun ω => u R ω y) (fun ω => u R ω y) P| ≤ K := by
    simpa only [sub_self, norm_zero, mul_zero, add_zero, Real.one_rpow, mul_one] using
      hcov R hR y y
  obtain ⟨V, hVm, hVω, hVy, hVmean, hVsq, hVB⟩ :=
    exists_measurable_version_with_bounded_moments (hjoint R hR) (hLp R hR) (hmean R hR) hdiag
  have hfield : ∀ᵐ ω ∂P, Integrable (fun y => χ y * V ω y) := by
    filter_upwards [hVω] with ω hω
    refine (hint R hR ω).congr ?_
    filter_upwards [hω] with y hy
    rw [hy]
  have hcovV : ∀ᵐ p : E4 × E4 ∂(volume.prod volume),
      |covariance (fun ω => V ω p.1) (fun ω => V ω p.2) P| ≤
        K * (1 + R * ‖p.1 - p.2‖) ^ (-β) := by
    have hfst := (Measure.quasiMeasurePreserving_fst
      (μ := (volume : Measure E4)) (ν := (volume : Measure E4))).tendsto_ae.eventually hVy
    have hsnd := (Measure.quasiMeasurePreserving_snd
      (μ := (volume : Measure E4)) (ν := (volume : Measure E4))).tendsto_ae.eventually hVy
    filter_upwards [hfst, hsnd] with p hp1 hp2
    rw [← covariance_eq_of_ae_eq hp1 hp2]
    exact hcov R hR p.1 p.2
  have hsq : ∀ z, χ z ≠ 0 → Integrable (fun ω => V ω z ^ 2) P := fun z _ => hVsq z
  have hVB' : ∀ z, χ z ≠ 0 → ∫ ω, V ω z ^ 2 ∂P ≤ K := fun z _ => hVB z
  have hheat' (t : ℝ) (ht : 0 < t) : R ^ β * (∫ ω,
      (∫ ξ : E4, Real.exp (-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2)) *
        ‖𝓕 (fun x => ((χ x * V ω x : ℝ) : ℂ)) ξ‖ ^ 2) ∂P) ≤ M * t ^ (-(β / 2)) := by
    have h := hheat R t hR0 ht V hVm hsq hVB' hVmean hfield hcovV
    have heq : K * (1 * (C * t ^ (-β / 2)) * ∫ y, |χ y|) = M * t ^ (-(β / 2)) := by
      have hexp : -β / 2 = -(β / 2) := by ring
      rw [hexp]
      dsimp [M]
      ring
    rw [heq] at h
    exact h
  have hspec := lintegral_fourier_energy_le_of_heat 4 hVm hgm.measurable hg
    (B := K) (A := R ^ β) (M := M) (s := s) (a := β / 2)
    (Real.rpow_nonneg hR0.le _) hM hs0 hsa hsq hVB' hfield hheat'
  calc
    (∫⁻ ω, fourierNegEnergy 4 s (fun x => R ^ (β / 2) * (χ x * u R ω x)) ∂P) =
        ∫⁻ ω, (∫⁻ ξ : E4, ENNReal.ofReal
          ((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (-s) *
            (R ^ β * ‖𝓕 (fun x => ((χ x * V ω x : ℝ) : ℂ)) ξ‖ ^ 2))) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hVω] with ω hω
      apply fourierNegEnergy_scale_of_ae_eq 4 s β R hR0
      filter_upwards [hω] with x hx
      rw [hx]
    _ ≤ ENNReal.ofReal (M * Real.Gamma (s - β / 2) / Real.Gamma s) := hspec

/-! ### The dual from its values on a dense sequence -/

private theorem R15_dualCoords {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace (H →L[ℝ] ℝ)]
    [BorelSpace (H →L[ℝ] ℝ)] (v : ℕ → H) (hv : DenseRange v) :
    ∃ inv : (ℕ → ℝ) → (H →L[ℝ] ℝ), Measurable inv ∧
      ∀ Γ : H →L[ℝ] ℝ, inv (fun n => Γ (v n)) = Γ := by
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  set r := InnerProductSpace.toDual ℝ H with hr
  set e : H → (ℕ → ℝ) := fun h n => r h (v n) with he
  have hec : Continuous e :=
    continuous_pi fun n => (continuous_eval_const (v n)).comp r.continuous
  have hei : Function.Injective e := by
    intro x y h
    apply r.injective
    exact DFunLike.coe_injective (hv.equalizer (r x).continuous (r y).continuous h)
  have hemb : MeasurableEmbedding e := hec.measurableEmbedding hei
  refine ⟨fun x => r (hemb.invFun x), r.continuous.measurable.comp hemb.measurable_invFun,
    fun Γ => ?_⟩
  have h : (fun n => Γ (v n)) = e (r.symm Γ) := by
    funext n
    simp only [he, r.apply_symm_apply]
  show r (hemb.invFun fun n => Γ (v n)) = Γ
  rw [h, hemb.leftInverse_invFun, r.apply_symm_apply]

/-! ### Gluing -/

theorem R15_gluing_holds : R15_gluing := by
  intro ν hν T hT s hs U hU Ω _ P _ Z hZ
  have hUm : MeasurableSet U := hU.1.measurableSet
  have hUb : Bornology.IsBounded U := hU.2.1
  let : MeasurableSpace (domainSobolevZero hs.le U →L[ℝ] ℝ) := borel _
  have : BorelSpace (domainSobolevZero hs.le U →L[ℝ] ℝ) := ⟨rfl⟩
  let : MeasurableSpace (domainSobolevZero hs.le U) := borel _
  have : BorelSpace (domainSobolevZero hs.le U) := ⟨rfl⟩
  set ν₀ : Measure ℝ := gaussianReal 0 (ν ^ 2).toNNReal with hν₀
  have hmass : massesLaw ν = Sandpile.centeredMassLaw 4 ν₀ := rfl
  have hid : MemLp (id : ℝ → ℝ) 2 ν₀ := memLp_id_gaussianReal' 2 (by simp)
  have hsq2 : Integrable (fun z : ℝ => z ^ 2) ν₀ := hid.integrable_sq
  have hpos : Integrable (fun z : ℝ => max z 0) ν₀ := (hid.integrable one_le_two).pos_part
  set ε : ℝ := min (s / 4) (1 / 2) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (by norm_num)
  set t : ℝ := s / 2 with htdef
  have hts : t < s := by rw [htdef]; linarith
  have hεt : ε < t := lt_of_le_of_lt (min_le_left _ _) (by rw [htdef]; linarith)
  obtain ⟨K, hK, hcovbd⟩ := Sandpile.Support.exists_d4_covariance_decay
    Sandpile.External.heatKernelBounds ν₀ hsq2 hpos T hT ε hε hε1
  -- the centred lattice field and its normalisation
  set f : ℝ → (Sandpile.Site 4 → ℝ) → Sandpile.Site 4 → ℝ := fun N σ x =>
    Sandpile.odometer σ ⌊T * N ^ 2⌋₊ x - Sandpile.meanOdometer (massesLaw ν) ⌊T * N ^ 2⌋₊
    with hf
  have hfm : ∀ N x, Measurable (fun σ => f N σ x) := fun N x =>
    (Sandpile.measurable_odometer _ x).sub measurable_const
  set F : ℝ → (Sandpile.Site 4 → ℝ) → Sandpile.Site 4 → ℝ := fun N σ x => N ^ (-ε) * f N σ x
    with hF
  have hmemF : ∀ N : ℝ, ∀ x : Sandpile.Site 4, MemLp (fun σ => F N σ x) 2 (massesLaw ν) := by
    intro N x
    exact ((Sandpile.Support.memLp_two_odometer ν₀ hsq2 (by norm_num) _ x).sub
      (memLp_const _)).const_mul _
  have hmeanF : ∀ N : ℝ, ∀ x : Sandpile.Site 4, ∫ σ, F N σ x ∂(massesLaw ν) = 0 := by
    intro N x
    have hix : Integrable (fun σ : Sandpile.Site 4 → ℝ =>
        Sandpile.odometer σ ⌊T * N ^ 2⌋₊ x) (massesLaw ν) :=
      Sandpile.Support.integrable_odometer ν₀ hpos (by norm_num) _ x
    show ∫ σ, N ^ (-ε) * (Sandpile.odometer σ ⌊T * N ^ 2⌋₊ x -
      Sandpile.meanOdometer (massesLaw ν) ⌊T * N ^ 2⌋₊) ∂(massesLaw ν) = 0
    have hmean : ∫ σ, Sandpile.odometer σ ⌊T * N ^ 2⌋₊ x ∂(massesLaw ν)
        = Sandpile.meanOdometer (massesLaw ν) ⌊T * N ^ 2⌋₊ :=
      Sandpile.Support.integral_odometer_eq ν₀ (by norm_num) _ x
    rw [integral_const_mul, integral_sub hix (integrable_const _), integral_const, hmean]
    simp
  set u : ℝ → (Sandpile.Site 4 → ℝ) → E4 → ℝ := fun N σ y => F N σ (fun i => ⌊N * y i⌋)
    with hu
  have hjm : ∀ N, Measurable (fun p : (Sandpile.Site 4 → ℝ) × E4 =>
      f N p.1 (fun i => ⌊N * p.2 i⌋)) := by
    intro N
    have h : Measurable (fun q : (Sandpile.Site 4 → ℝ) × Sandpile.Site 4 => f N q.1 q.2) :=
      measurable_from_prod_countable_left fun x => hfm N x
    exact h.comp (measurable_fst.prodMk ((Measurable.of_eval fun i =>
      Sandpile.Support.measurable_coord N i).comp measurable_snd))
  set χ : E4 → ℝ := U.indicator (fun _ => (1 : ℝ)) with hχ
  set g : ℝ → (Sandpile.Site 4 → ℝ) → E4 → ℝ := fun N σ => U.indicator (embed N (f N σ))
    with hg
  have hχg : ∀ N σ y, χ y * f N σ (fun i => ⌊N * y i⌋) = g N σ y := by
    intro N σ y
    by_cases hy : y ∈ U
    · simp only [hχ, hg, Set.indicator_of_mem hy, one_mul]
      rfl
    · simp only [hχ, hg, Set.indicator_of_notMem hy, zero_mul]
  have hg2 : ∀ N σ, MemLp (g N σ) 2 volume := fun N σ =>
    (memLp_indicator_iff_restrict hUm).2 (memLp_embed_restrict hUb hUm N (f N σ))
  have hg1 : ∀ N σ, Integrable (g N σ) := by
    intro N σ
    have : IsFiniteMeasure ((volume : Measure E4).restrict U) :=
      isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
    exact (integrable_indicator_iff hUm).2
      ((memLp_embed_restrict hUb hUm N (f N σ)).integrable one_le_two)
  have hrep : ∀ N σ (φ : testFnSubmodule U),
      latticeField hs.le hU ν T N σ (domainTestMapZero hs.le U φ) = ∫ x, g N σ x * φ.1 x := by
    intro N σ φ
    refine (latticeDomainDual_test hs.le hUb hUm N (f N σ) φ).trans ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ U
    · simp only [hg, Set.indicator_of_mem hx]
    · have h0 : φ.1 x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hx (φ.property.2.2 h))
      simp only [h0, mul_zero]
  have hΓm : ∀ N, Measurable (latticeField hs.le hU ν T N) := by
    intro N
    exact (measurable_latticeDomainDual hs.le hUb hUm N).comp
      (Measurable.of_eval fun x => hfm N x)
  -- the uniform energy bound
  have hcovu : ∀ N : ℝ, 1 ≤ N → ∀ y y' : E4,
      |covariance (fun σ => u N σ y) (fun σ => u N σ y') (massesLaw ν)| ≤
        K * (1 + Real.sqrt (4 : ℕ)) ^ (2 * ε) * (1 + N * ‖y - y'‖) ^ (-(2 * ε)) := by
    intro N hN y y'
    refine le_trans (hcovbd N hN _ _) ?_
    have hcomp := Sandpile.Support.rpow_neg_latticeDist_le (d := 4) (2 * ε) (by linarith) N
      (le_trans zero_le_one hN) y y'
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hcomp hK
  have hexp : 2 * ε / 2 = ε := by ring
  obtain ⟨C, hC, henergy⟩ := R15_energy hUm hUb (2 * ε) (K * (1 + Real.sqrt (4 : ℕ)) ^ (2 * ε))
    (by linarith) (by linarith [min_le_right (s / 4) (1 / 2 : ℝ)]) t (by rw [hexp]; exact hεt)
    (massesLaw ν) u
    (fun N _ σ => by
      refine ((hg1 N σ).const_mul (N ^ (-ε))).congr (Filter.Eventually.of_forall fun y => ?_)
      show N ^ (-ε) * g N σ y = χ y * (N ^ (-ε) * f N σ (fun i => ⌊N * y i⌋))
      rw [← hχg]
      ring)
    (fun N _ => ((hjm N).const_mul (N ^ (-ε))).aestronglyMeasurable)
    (fun N _ y => hmemF N _) (fun N _ y => hmeanF N _) hcovu
  set B : ℝ → (Sandpile.Site 4 → ℝ) → ℝ≥0∞ := fun N σ => sobolevNormSq 4 (-t) (g N σ) with hB
  have hBE : ∀ N : ℝ, 1 ≤ N → ∫⁻ σ, B N σ ∂(massesLaw ν) ≤ C := by
    intro N hN
    refine le_trans (le_of_eq (lintegral_congr fun σ => ?_)) (henergy N hN)
    have h : (fun x => N ^ (2 * ε / 2) * (χ x * u N σ x)) = g N σ := by
      funext x
      have h1 : N ^ ε * N ^ (-ε) = 1 := by
        rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one hN), add_neg_cancel, Real.rpow_zero]
      rw [hexp, ← hχg]
      show N ^ ε * (χ x * (N ^ (-ε) * f N σ (fun i => ⌊N * x i⌋))) = _
      linear_combination (χ x * f N σ (fun i => ⌊N * x i⌋)) * h1
    rw [h]
    rfl
  have hBm : ∀ N, AEMeasurable (B N) (massesLaw ν) := by
    intro N
    have h := aemeasurable_fourierNegEnergy_field 4 t (massesLaw ν)
      (u := fun σ y => f N σ (fun i => ⌊N * y i⌋)) (hjm N).aestronglyMeasurable
      (χ := χ) (measurable_const.indicator hUm)
    refine h.congr (Filter.Eventually.of_forall fun σ => ?_)
    show fourierNegEnergy 4 t (fun x => χ x * f N σ (fun i => ⌊N * x i⌋)) = B N σ
    rw [show (fun x => χ x * f N σ (fun i => ⌊N * x i⌋)) = g N σ from funext (hχg N σ)]
    rfl
  -- tightness of the laws
  have htight : IsTightMeasureSet (Set.range (fun N : Set.Ici (1 : ℝ) =>
      Measure.map (latticeField hs.le hU ν T N) (massesLaw ν))) := by
    refine isTightMeasureSet_map_of_tail (massesLaw ν) (Set.Ici (1 : ℝ))
      (latticeField hs.le hU ν T) hΓm B ?_ ?_
    · intro η hη
      have hη0 : ENNReal.ofReal η ≠ 0 := (ENNReal.ofReal_pos.2 hη).ne'
      set M : ℝ≥0∞ := C / ENNReal.ofReal η + 1 with hM
      have hMtop : M ≠ ∞ :=
        ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top hC hη0, ENNReal.one_ne_top⟩
      have hM0 : M ≠ 0 := (lt_of_lt_of_le zero_lt_one le_add_self).ne'
      refine ⟨M, hMtop, fun N hN => ?_⟩
      have h1 : massesLaw ν {σ | M < B N σ} ≤ massesLaw ν {σ | M ≤ B N σ} :=
        measure_mono fun σ (h : M < B N σ) => h.le
      refine h1.trans ((meas_ge_le_lintegral_div (hBm N) hM0 hMtop).trans ?_)
      refine ENNReal.div_le_of_le_mul ((hBE N hN).trans ?_)
      rw [hM, mul_add, mul_one, ENNReal.mul_div_cancel hη0 ENNReal.ofReal_ne_top]
      exact le_self_add
    · intro r hr
      set Kc : Set (domainSobolevZero hs.le U →L[ℝ] ℝ) :=
        {Γ | ∃ h ∈ R15_class U t r,
          ∀ φ : testFnSubmodule U, Γ (domainTestMapZero hs.le U φ) = ∫ x, h x * φ.1 x} with hKc
      have htb : TotallyBounded Kc := R15_compact hs.le hts hU.1 hUb r hr.le
      refine ⟨closure Kc, htb.closure.isCompact_of_isClosed isClosed_closure,
        fun N _ σ hσ => subset_closure ⟨g N σ, ⟨hg1 N σ, hg2 N σ, ?_, hσ⟩, hrep N σ⟩⟩
      intro x hx
      exact Set.indicator_of_notMem hx _
  -- convergence of the laws
  set v : testFnSubmodule U → domainSobolevZero hs.le U := ⇑(domainTestMapZero hs.le U) with hv
  have huniv : ∀ φ : testFnSubmodule U, IsTestFn Set.univ φ.1 := fun φ =>
    ⟨φ.property.1, φ.property.2.1, Set.subset_univ _⟩
  have hfin : ∀ (m : ℕ) (χs : Fin m → testFnSubmodule U),
      TendstoInDistribution (fun (N : ℝ) (σ : Sandpile.Site 4 → ℝ) (i : Fin m) =>
          latticeField hs.le hU ν T N σ (v (χs i)))
        atTop (fun ω i => Z (χs i).1 ω) (fun _ => massesLaw ν) P := by
    intro m χs
    have h := hZ m (fun i => (χs i).1) (fun i => huniv _)
    have heq : (fun (N : ℝ) (σ : Sandpile.Site 4 → ℝ) (i : Fin m) =>
          latticeField hs.le hU ν T N σ (v (χs i)))
        = fun (N : ℝ) (σ : Sandpile.Site 4 → ℝ) (i : Fin m) =>
          latticePairing N (f N σ) (χs i).1 := by
      funext N σ i
      exact latticeDomainDual_test hs.le hUb hUm N (f N σ) (χs i)
    rw [heq]
    exact h
  have hZm : ∀ φ : testFnSubmodule U, AEMeasurable (Z φ.1) P := by
    intro φ
    exact (measurable_pi_apply (0 : Fin 1)).comp_aemeasurable
      (hfin 1 (fun _ => φ)).aemeasurable_limit
  have hmassP : IsProbabilityMeasure (massesLaw ν) := inferInstance
  set p : ℝ → ProbabilityMeasure (domainSobolevZero hs.le U →L[ℝ] ℝ) := fun N =>
    ⟨Measure.map (latticeField hs.le hU ν T N) (massesLaw ν),
      inferInstance⟩ with hp
  have hev : ∀ w : domainSobolevZero hs.le U,
      Continuous (fun Γ : domainSobolevZero hs.le U →L[ℝ] ℝ => Γ w) := fun w =>
    continuous_eval_const w
  set G : testFnSubmodule U → ProbabilityMeasure ℝ := fun φ =>
    ⟨P.map (Z φ.1), inferInstance⟩ with hG
  set Q : domainSobolevZero hs.le U → ProbabilityMeasure ℝ :=
    Function.extend v G (fun _ => G 0) with hQ
  have hvinj : Function.Injective v := domainTestMapZero_injective hs.le U hU.1
  have hscl : ∀ w ∈ Set.range v, Tendsto (fun N => (p N).map
      (fun Γ : domainSobolevZero hs.le U →L[ℝ] ℝ => Γ w)) atTop (𝓝 (Q w)) := by
    rintro _ ⟨φ, rfl⟩
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (hfin 1 (fun _ => φ)).tendsto (continuous_apply (0 : Fin 1))
    have hQφ : Q (v φ) = G φ := hvinj.extend_apply _ _ _
    rw [hQφ]
    have e1 : ∀ N, (p N).map (fun Γ : domainSobolevZero hs.le U →L[ℝ] ℝ => Γ (v φ))
        = ProbabilityMeasure.map
          ⟨(massesLaw ν).map (fun σ (_ : Fin 1) => latticeField hs.le hU ν T N σ (v φ)),
            inferInstance⟩
          (fun y : Fin 1 → ℝ => y 0) := by
      intro N
      apply Subtype.ext
      show Measure.map (fun Γ : domainSobolevZero hs.le U →L[ℝ] ℝ => Γ (v φ))
          (Measure.map (latticeField hs.le hU ν T N) (massesLaw ν))
        = Measure.map (fun y : Fin 1 → ℝ => y 0) (Measure.map
          (fun σ (_ : Fin 1) => latticeField hs.le hU ν T N σ (v φ)) (massesLaw ν))
      rw [Measure.map_map (hev _).measurable (hΓm N),
        AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 0).aemeasurable
          ((hfin 1 (fun _ => φ)).forall_aemeasurable N)]
      rfl
    have e2 : G φ = ProbabilityMeasure.map
        ⟨P.map (fun ω (_ : Fin 1) => Z φ.1 ω),
          inferInstance⟩
        (fun y : Fin 1 → ℝ => y 0) := by
      apply Subtype.ext
      show Measure.map (Z φ.1) P = Measure.map (fun y : Fin 1 → ℝ => y 0)
        (Measure.map (fun ω (_ : Fin 1) => Z φ.1 ω) P)
      rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply 0).aemeasurable
        (hfin 1 (fun _ => φ)).aemeasurable_limit]
      rfl
    rw [e2]
    exact h1.congr fun N => (e1 N).symm
  have hT' : IsTightMeasureSet
      {((q : ProbabilityMeasure (domainSobolevZero hs.le U →L[ℝ] ℝ)) :
        Measure (domainSobolevZero hs.le U →L[ℝ] ℝ)) |
        q ∈ Set.range (fun N : Set.Ici (1 : ℝ) => p N)} := by
    have heq : {((q : ProbabilityMeasure (domainSobolevZero hs.le U →L[ℝ] ℝ)) :
          Measure (domainSobolevZero hs.le U →L[ℝ] ℝ)) |
          q ∈ Set.range (fun N : Set.Ici (1 : ℝ) => p N)}
        = Set.range (fun N : Set.Ici (1 : ℝ) =>
          Measure.map (latticeField hs.le hU ν T N) (massesLaw ν)) := by
      ext m
      constructor
      · rintro ⟨q, ⟨N, rfl⟩, rfl⟩
        exact ⟨N, rfl⟩
      · rintro ⟨N, rfl⟩
        exact ⟨p N, ⟨N, rfl⟩, rfl⟩
    rw [heq]
    exact htight
  have hPT : ∀ᶠ N in (atTop : Filter ℝ), p N ∈ Set.range (fun N : Set.Ici (1 : ℝ) => p N) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
    exact ⟨⟨N, hN⟩, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : ProbabilityMeasure (domainSobolevZero hs.le U →L[ℝ] ℝ),
      Tendsto p atTop (𝓝 μ) := by
    obtain ⟨μ, hμ, -⟩ := @exists_tendsto_strongDual_of_tight_test_laws
      (domainSobolevZero hs.le U) ℝ inferInstance inferInstance inferInstance (borel _) ⟨rfl⟩
      inferInstance (borel (domainSobolevZero hs.le U →L[ℝ] ℝ))
      (@BorelSpace.mk _ _ (borel _) rfl) atTop inferInstance
      (Set.range v) (domainTestMapZero_denseRange hs.le U) p Q
      (Set.range (fun N : Set.Ici (1 : ℝ) => p N)) hT' hPT hscl
    exact ⟨μ, hμ⟩
  -- the finite dimensional laws of the limit
  have hlaw : ∀ (m : ℕ) (χs : Fin m → testFnSubmodule U),
      P.map (fun ω i => Z (χs i).1 ω)
        = (μ : Measure (domainSobolevZero hs.le U →L[ℝ] ℝ)).map
          (fun Γ i => Γ (v (χs i))) := by
    intro m χs
    have hec : Continuous (fun (Γ : domainSobolevZero hs.le U →L[ℝ] ℝ) (i : Fin m) =>
        Γ (v (χs i))) := continuous_pi fun i => hev _
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ hec
    have e1 : ∀ N, (p N).map (fun Γ i => Γ (v (χs i)))
        = ⟨(massesLaw ν).map (fun σ i => latticeField hs.le hU ν T N σ (v (χs i))),
          inferInstance⟩ := by
      intro N
      apply Subtype.ext
      show Measure.map (fun (Γ : domainSobolevZero hs.le U →L[ℝ] ℝ) i => Γ (v (χs i)))
          (Measure.map (latticeField hs.le hU ν T N) (massesLaw ν))
        = Measure.map (fun σ i => latticeField hs.le hU ν T N σ (v (χs i))) (massesLaw ν)
      rw [Measure.map_map hec.measurable (hΓm N)]
      rfl
    have h2 := tendsto_nhds_unique (h1.congr e1) (hfin m χs).tendsto
    have h3 := congrArg (fun q : ProbabilityMeasure (Fin m → ℝ) => (q : Measure (Fin m → ℝ))) h2
    simpa only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.coe_mk] using h3.symm
  have hseq : ∀ χs : ℕ → testFnSubmodule U,
      P.map (fun ω n => Z (χs n).1 ω)
        = (μ : Measure (domainSobolevZero hs.le U →L[ℝ] ℝ)).map
          (fun Γ n => Γ (v (χs n))) := by
    intro χs
    have hZs : AEMeasurable (fun ω n => Z (χs n).1 ω) P :=
      AEMeasurable.of_eval fun n => hZm _
    have hec : Continuous (fun (Γ : domainSobolevZero hs.le U →L[ℝ] ℝ) (n : ℕ) =>
        Γ (v (χs n))) := continuous_pi fun n => hev _
    have hP1 : IsProbabilityMeasure (P.map (fun ω n => Z (χs n).1 ω)) :=
      inferInstance
    have hP2 : IsProbabilityMeasure ((μ : Measure (domainSobolevZero hs.le U →L[ℝ] ℝ)).map
        (fun Γ n => Γ (v (χs n)))) :=
      inferInstance
    refine IsProjectiveLimit.unique (ι := ℕ) (α := fun _ => ℝ)
      (P := fun J : Finset ℕ => (P.map (fun ω n => Z (χs n).1 ω)).map J.restrict)
      (fun _ => rfl) (fun J => ?_)
    set e := J.equivFin.symm with he
    set back : (Fin J.card → ℝ) → (J → ℝ) := fun y j => y (J.equivFin j) with hback
    have hbm : Measurable back := Measurable.of_eval fun j => measurable_pi_apply _
    have h := hlaw J.card (fun i => χs (e i))
    have h' := congrArg (fun m => Measure.map back m) h
    have hZJ : AEMeasurable (fun ω (i : Fin J.card) => Z (χs (e i)).1 ω) P :=
      AEMeasurable.of_eval fun i => hZm _
    have hecJ : Continuous (fun (Γ : domainSobolevZero hs.le U →L[ℝ] ℝ) (i : Fin J.card) =>
        Γ (v (χs (e i)))) := continuous_pi fun i => hev _
    rw [AEMeasurable.map_map_of_aemeasurable hbm.aemeasurable hZJ,
      Measure.map_map hbm hecJ.measurable] at h'
    beta_reduce
    rw [Measure.map_map (Finset.measurable_restrict J) hec.measurable,
      AEMeasurable.map_map_of_aemeasurable (Finset.measurable_restrict J).aemeasurable hZs]
    have e3 : back ∘ (fun ω (i : Fin J.card) => Z (χs (e i)).1 ω)
        = J.restrict ∘ fun ω n => Z (χs n).1 ω := by
      funext ω j
      simp [hback, he, Finset.restrict]
    have e4 : back ∘ (fun (Γ : domainSobolevZero hs.le U →L[ℝ] ℝ) (i : Fin J.card) =>
          Γ (v (χs (e i))))
        = J.restrict ∘ fun (Γ : domainSobolevZero hs.le U →L[ℝ] ℝ) n => Γ (v (χs n)) := by
      funext Γ j
      simp [hback, he, Finset.restrict]
    rw [e3, e4] at h'
    exact h'.symm
  -- the field on the given space
  obtain ⟨φs, hφs⟩ := exists_dense_domain_tests hs.le U
  obtain ⟨inv, hinvm, hinve⟩ : ∃ inv : (ℕ → ℝ) → (domainSobolevZero hs.le U →L[ℝ] ℝ),
      Measurable inv ∧ ∀ Λ : domainSobolevZero hs.le U →L[ℝ] ℝ,
        inv (fun n => Λ (v (φs n))) = Λ :=
    @R15_dualCoords (domainSobolevZero hs.le U) inferInstance inferInstance inferInstance
      inferInstance (borel (domainSobolevZero hs.le U →L[ℝ] ℝ))
      (@BorelSpace.mk _ _ (borel _) rfl) (fun n => v (φs n)) hφs
  set eS : (domainSobolevZero hs.le U →L[ℝ] ℝ) → (ℕ → ℝ) := fun Γ n => Γ (v (φs n)) with heS
  have heSc : Continuous eS := continuous_pi fun n => hev _
  set Zm : ℕ → Ω → ℝ := fun n => (hZm (φs n)).mk _ with hZmk
  have hZmm : Measurable (fun ω n => Zm n ω) :=
    Measurable.of_eval fun n => (hZm (φs n)).measurable_mk
  have hZmae : ∀ᵐ ω ∂P, (fun n => Z (φs n).1 ω) = fun n => Zm n ω := by
    have h : ∀ᵐ ω ∂P, ∀ n, Z (φs n).1 ω = Zm n ω :=
      ae_all_iff.2 fun n => (hZm (φs n)).ae_eq_mk
    filter_upwards [h] with ω hω
    exact funext hω
  set Γ : Ω → (domainSobolevZero hs.le U →L[ℝ] ℝ) := fun ω => inv (fun n => Zm n ω) with hΓ
  have hΓmeas : Measurable Γ := hinvm.comp hZmm
  refine ⟨Γ, hΓmeas, fun φ => ?_, ?_⟩
  · set χs : ℕ → testFnSubmodule U := fun n => Nat.casesOn n φ φs with hχs
    have hZs : AEMeasurable (fun ω n => Z (χs n).1 ω) P :=
      AEMeasurable.of_eval fun n => hZm _
    have hec : Continuous (fun (Γ : domainSobolevZero hs.le U →L[ℝ] ℝ) (n : ℕ) =>
        Γ (v (χs n))) := continuous_pi fun n => hev _
    set S : Set (ℕ → ℝ) := {x | x 0 = inv (fun n => x (n + 1)) (v φ)} with hS
    have hSm : MeasurableSet S := by
      refine measurableSet_eq_fun (measurable_pi_apply 0) ?_
      exact (hev (v φ)).measurable.comp
        (hinvm.comp (Measurable.of_eval fun n => measurable_pi_apply (n + 1)))
    have h1 : ∀ᵐ x ∂((μ : Measure (domainSobolevZero hs.le U →L[ℝ] ℝ)).map
        (fun Γ n => Γ (v (χs n)))), x ∈ S := by
      rw [ae_map_iff hec.measurable.aemeasurable (show MeasurableSet {x | x ∈ S} from hSm)]
      refine Filter.Eventually.of_forall fun Λ => ?_
      show Λ (v φ) = inv (eS Λ) (v φ)
      exact (DFunLike.congr_fun (hinve Λ) (v φ)).symm
    rw [← hseq χs] at h1
    filter_upwards [ae_of_ae_map hZs h1, hZmae] with ω h2 h3
    have h4 : Z φ.1 ω = inv (fun n => Z (φs n).1 ω) (v φ) := h2
    rw [h4, h3]
  · have hΓlaw : P.map Γ = (μ : Measure (domainSobolevZero hs.le U →L[ℝ] ℝ)) := by
      have h1 : P.map (fun ω n => Zm n ω)
          = (μ : Measure (domainSobolevZero hs.le U →L[ℝ] ℝ)).map eS := by
        rw [← Measure.map_congr hZmae]
        exact hseq φs
      have h2 : P.map Γ = (P.map (fun ω n => Zm n ω)).map inv :=
        (Measure.map_map hinvm hZmm).symm
      rw [h2, h1, Measure.map_map hinvm heSc.measurable,
        show inv ∘ eS = id from funext hinve, Measure.map_id]
    refine
      { forall_aemeasurable := fun N => (hΓm N).aemeasurable
        aemeasurable_limit := hΓmeas.aemeasurable
        tendsto := ?_ }
    have h : (⟨P.map Γ, inferInstance⟩ :
        ProbabilityMeasure (domainSobolevZero hs.le U →L[ℝ] ℝ)) = μ := Subtype.ext hΓlaw
    rw [h]
    exact hμ

end D4
