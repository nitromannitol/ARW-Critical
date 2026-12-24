-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
H03d, the duality step of lem:heat (l.876-881 of the text): a nonnegative distributional
subsolution of the heat equation with zero initial value and polynomially growing mass
vanishes almost everywhere.  It is integrated against the backward heat potential of a
nonnegative smooth compactly supported function in `(0,T) × ℝ⁴`, cut off in a ball of radius
`R`, and then `R → ∞`.

The potential is written as `∫ K(v) φ(q + v) dv` with `K(r, y) = 1_{r>0} r⁻² exp(-2|y|²/r)`,
a constant multiple of the heat kernel of `Δ/8`; the constant plays no role.
-/
import D4.Proofs.Shared.HeatSteps
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.Unique

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology ContDiff Convolution

namespace D4

private noncomputable def H03d_K (v : ℝ × E4) : ℝ :=
  if 0 < v.1 then (v.1 ^ 2)⁻¹ * Real.exp (-(2 * ‖v.2‖ ^ 2 / v.1)) else 0

private noncomputable def H03d_G (z : E4) : ℝ := Real.exp (-(2 * ‖z‖ ^ 2))

private noncomputable def H03d_c : ℝ := ∫ z : E4, H03d_G z

private noncomputable def H03d_Psi (g : ℝ × E4 → ℝ) (q : ℝ × E4) : ℝ :=
  ∫ v, H03d_K v * g (q + v)

private noncomputable def H03d_D (w : ℝ × E4) (g : ℝ × E4 → ℝ) : ℝ × E4 → ℝ :=
  fun p => fderiv ℝ g p w

private noncomputable def H03d_e (i : Fin 4) : ℝ × E4 := (0, EuclideanSpace.single i 1)

private instance H03d_haar : (volume : Measure (ℝ × E4)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

private instance H03d_negInv : (volume : Measure (ℝ × E4)).IsNegInvariant := by
  refine ⟨?_⟩
  show Measure.map Neg.neg (volume : Measure (ℝ × E4)) = volume
  rw [Measure.volume_eq_prod]
  exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    (Measure.measurePreserving_neg (volume : Measure E4))).map_eq

/-! ### Gaussians -/

private lemma H03d_gauss {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : E4 => Real.exp (-b * ‖z‖ ^ 2)) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _).ne'

private lemma H03d_G_int : Integrable H03d_G := by
  have h := H03d_gauss (b := 2) two_pos
  simp only [neg_mul] at h
  exact h

private lemma H03d_c_pos : 0 < H03d_c := by
  have h : H03d_c = ∫ z : E4, Real.exp (-2 * ‖z‖ ^ 2) := by
    simp only [H03d_c, H03d_G, neg_mul]
  rw [h, GaussianFourier.integral_rexp_neg_mul_sq_norm two_pos]
  exact Real.rpow_pos_of_pos (div_pos Real.pi_pos two_pos) _

private lemma H03d_G_cont : Continuous H03d_G := by
  unfold H03d_G
  fun_prop

private lemma H03d_G_bound {C : ℝ} (hC : 0 ≤ C) (z : E4) {a : ℝ} (ha : |a| ≤ C * (1 + ‖z‖)) :
    ‖H03d_G z * a‖ ≤ 2 * C * Real.exp (-1 * ‖z‖ ^ 2) := by
  have hz := norm_nonneg z
  have h1 : H03d_G z ≤ Real.exp (-1 * ‖z‖ ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith [sq_nonneg ‖z‖]
  have h2 : H03d_G z * ‖z‖ ≤ Real.exp (-1 * ‖z‖ ^ 2) := by
    have h3 : ‖z‖ ≤ Real.exp (‖z‖ ^ 2) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      nlinarith [sq_nonneg (‖z‖ - 1)]
    calc H03d_G z * ‖z‖ ≤ H03d_G z * Real.exp (‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg _)
      _ = Real.exp (-1 * ‖z‖ ^ 2) := by
          unfold H03d_G
          rw [← Real.exp_add]
          congr 1
          ring
  have hG : 0 ≤ H03d_G z := Real.exp_nonneg _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hG]
  calc H03d_G z * |a| ≤ H03d_G z * (C * (1 + ‖z‖)) := mul_le_mul_of_nonneg_left ha hG
    _ = C * (H03d_G z + H03d_G z * ‖z‖) := by ring
    _ ≤ C * (Real.exp (-1 * ‖z‖ ^ 2) + Real.exp (-1 * ‖z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC
    _ = 2 * C * Real.exp (-1 * ‖z‖ ^ 2) := by ring

private lemma H03d_G_mul {a : E4 → ℝ} (ha : Continuous a) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ z, |a z| ≤ C * (1 + ‖z‖)) : Integrable (fun z => H03d_G z * a z) := by
  refine Integrable.mono' ((H03d_gauss (b := 1) one_pos).const_mul (2 * C))
    (H03d_G_cont.mul ha).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  exact H03d_G_bound hC z (hb z)

private lemma H03d_G_bdd {a : E4 → ℝ} (ha : Continuous a) {C : ℝ} (hb : ∀ z, |a z| ≤ C) :
    Integrable (fun z => H03d_G z * a z) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  refine H03d_G_mul ha hC fun z => (hb z).trans ?_
  have := mul_nonneg hC (norm_nonneg z)
  linarith

/-! ### The kernel -/

private lemma H03d_scale {r : ℝ} (hr : 0 < r) (g : E4 → ℝ) :
    ∫ y, H03d_K (r, y) * g y = ∫ z, H03d_G z * g (Real.sqrt r • z) := by
  have h := Measure.integral_comp_smul (volume : Measure E4)
    (fun y => H03d_K (r, y) * g y) (Real.sqrt r)
  have h1 : ∀ z : E4, H03d_K (r, Real.sqrt r • z) * g (Real.sqrt r • z)
      = (r ^ 2)⁻¹ * (H03d_G z * g (Real.sqrt r • z)) := by
    intro z
    have h2 : 2 * ‖Real.sqrt r • z‖ ^ 2 / r = 2 * ‖z‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg r), mul_pow,
        Real.sq_sqrt hr.le, div_eq_iff hr.ne']
      ring
    unfold H03d_K H03d_G
    rw [ite_eq_left hr]
    dsimp only
    rw [h2, mul_assoc]
  have h3 : |(Real.sqrt r ^ Module.finrank ℝ E4)⁻¹| = (r ^ 2)⁻¹ := by
    have h4 : Module.finrank ℝ E4 = 4 := finrank_euclideanSpace_fin
    have h5 : Real.sqrt r ^ 4 = r ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hr.le]
    rw [h4, h5, abs_of_nonneg (by positivity)]
  rw [integral_congr_ae (Eventually.of_forall h1), integral_const_mul, h3, smul_eq_mul] at h
  exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 2 hr.ne')) h).symm

private lemma H03d_K_meas : Measurable H03d_K := by
  unfold H03d_K
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (by fun_prop) measurable_const

private lemma H03d_K_nonneg (v : ℝ × E4) : 0 ≤ H03d_K v := by
  unfold H03d_K
  split
  · exact mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Real.exp_nonneg _)
  · exact le_rfl

private lemma H03d_K_slice {r : ℝ} (hr : 0 < r) : Integrable (fun y : E4 => H03d_K (r, y)) := by
  have h := H03d_gauss (b := 2 / r) (div_pos two_pos hr)
  refine (h.const_mul ((r ^ 2)⁻¹)).congr (Eventually.of_forall fun y => ?_)
  show (r ^ 2)⁻¹ * Real.exp (-(2 / r) * ‖y‖ ^ 2) = H03d_K (r, y)
  unfold H03d_K
  rw [ite_eq_left hr]
  dsimp only
  congr 2
  ring

private lemma H03d_K_slab (M : ℝ) : IntegrableOn H03d_K (Set.Iic M ×ˢ Set.univ) := by
  have hS : MeasurableSet (Set.Iic M ×ˢ (Set.univ : Set E4)) :=
    measurableSet_Iic.prod MeasurableSet.univ
  rw [← integrable_indicator_iff hS, Measure.volume_eq_prod]
  have hm : AEStronglyMeasurable ((Set.Iic M ×ˢ (Set.univ : Set E4)).indicator H03d_K)
      ((volume : Measure ℝ).prod (volume : Measure E4)) :=
    (H03d_K_meas.indicator hS).aestronglyMeasurable
  have hval : ∀ (r : ℝ) (y : E4), (Set.Iic M ×ˢ (Set.univ : Set E4)).indicator H03d_K (r, y)
      = if r ≤ M then H03d_K (r, y) else 0 := by
    intro r y
    by_cases h : r ≤ M <;> simp [Set.indicator, h]
  have h0 : ∀ r : ℝ, ¬ 0 < r → ∀ y : E4, H03d_K (r, y) = 0 := by
    intro r hr y
    unfold H03d_K
    rw [ite_eq_right hr]
  refine (integrable_prod_iff hm).2 ⟨Eventually.of_forall fun r => ?_, ?_⟩
  · simp only [hval]
    by_cases hrM : r ≤ M
    · simp only [ite_eq_left hrM]
      by_cases hr : 0 < r
      · exact H03d_K_slice hr
      · simp only [h0 r hr]
        exact integrable_zero _ _ _
    · simp only [ite_eq_right hrM]
      exact integrable_zero _ _ _
  · have h1 : (fun r : ℝ => ∫ y : E4,
        ‖(Set.Iic M ×ˢ (Set.univ : Set E4)).indicator H03d_K (r, y)‖)
        = (Set.Ioc 0 M).indicator (fun _ => H03d_c) := by
      funext r
      by_cases hr : r ∈ Set.Ioc 0 M
      · rw [Set.indicator_of_mem hr]
        have h2 : ∀ y : E4, ‖(Set.Iic M ×ˢ (Set.univ : Set E4)).indicator H03d_K (r, y)‖
            = H03d_K (r, y) * 1 := by
          intro y
          rw [hval, ite_eq_left hr.2, Real.norm_of_nonneg (H03d_K_nonneg _), mul_one]
        rw [integral_congr_ae (Eventually.of_forall h2), H03d_scale hr.1 (fun _ => 1)]
        simp [H03d_c]
      · rw [Set.indicator_of_notMem hr]
        have h2 : ∀ y : E4, ‖(Set.Iic M ×ˢ (Set.univ : Set E4)).indicator H03d_K (r, y)‖
            = 0 := by
          intro y
          rw [hval]
          split_ifs with hrM
          · rw [h0 r (fun hr0 => hr ⟨hr0, hrM⟩), norm_zero]
          · rw [norm_zero]
        rw [integral_congr_ae (Eventually.of_forall h2), integral_zero]
    rw [h1, integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const measure_Ioc_lt_top.ne

private lemma H03d_K_loc : LocallyIntegrable H03d_K := by
  rw [locallyIntegrable_iff]
  intro k hk
  obtain ⟨M, hM⟩ := (hk.image continuous_fst).bddAbove
  refine (H03d_K_slab M).mono_set fun v hv => ?_
  exact ⟨hM ⟨v, hv, rfl⟩, trivial⟩

private lemma H03d_Kneg_loc : LocallyIntegrable (fun v => H03d_K (-v)) := by
  rw [locallyIntegrable_iff]
  intro k hk
  have h := ((Measure.measurePreserving_neg (volume : Measure (ℝ × E4))).integrableOn_comp_preimage
    (MeasurableEquiv.neg (ℝ × E4)).measurableEmbedding (f := H03d_K) (s := -k)).2
    (H03d_K_loc.integrableOn_isCompact hk.neg)
  rw [Set.neg_preimage, neg_neg] at h
  exact h

/-! ### The potential -/

private lemma H03d_Psi_integrable {g : ℝ × E4 → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (q : ℝ × E4) : Integrable (fun v => H03d_K v * g (q + v)) := by
  have h1 : HasCompactSupport (fun v => g (q + v)) := hc.comp_homeomorph (Homeomorph.addLeft q)
  exact H03d_K_loc.integrable_smul_right_of_hasCompactSupport
    (g := fun v => g (q + v)) (hg.comp (continuous_const.add continuous_id)) h1

private lemma H03d_Psi_conv (g : ℝ × E4 → ℝ) :
    H03d_Psi g = ((fun v => H03d_K (-v)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) := by
  funext q
  rw [convolution_def, ← integral_neg_eq_self]
  unfold H03d_Psi
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp [sub_neg_eq_add]

private lemma H03d_Psi_smooth {g : ℝ × E4 → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ContDiff ℝ ∞ (H03d_Psi g) := by
  rw [H03d_Psi_conv]
  exact hc.contDiff_convolution_right _ H03d_Kneg_loc hg

private lemma H03d_D_smooth {g : ℝ × E4 → ℝ} (hg : ContDiff ℝ ∞ g) (w : ℝ × E4) :
    ContDiff ℝ ∞ (H03d_D w g) :=
  (hg.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

private lemma H03d_D_compact {g : ℝ × E4 → ℝ} (hc : HasCompactSupport g) (w : ℝ × E4) :
    HasCompactSupport (H03d_D w g) :=
  hc.fderiv_apply ℝ w

private lemma H03d_D_supp {g : ℝ × E4 → ℝ} (w : ℝ × E4) :
    tsupport (H03d_D w g) ⊆ tsupport g :=
  tsupport_fderiv_apply_subset ℝ w

private lemma H03d_D_Psi {g : ℝ × E4 → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (w : ℝ × E4) : H03d_D w (H03d_Psi g) = H03d_Psi (H03d_D w g) := by
  funext q
  have h1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast le_top)
  have h := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) H03d_Kneg_loc h1 q
  unfold H03d_D
  rw [H03d_Psi_conv g, h.fderiv,
    convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ) H03d_Kneg_loc (hc.fderiv ℝ)
      (h1.continuous_fderiv one_ne_zero) q w,
    H03d_Psi_conv]

private lemma H03d_Psi_nonneg {g : ℝ × E4 → ℝ} (hg : ∀ p, 0 ≤ g p) (q : ℝ × E4) :
    0 ≤ H03d_Psi g q :=
  integral_nonneg fun _ => mul_nonneg (H03d_K_nonneg _) (hg _)

private lemma H03d_Psi_zero {g : ℝ × E4 → ℝ} {S : ℝ} (hg : ∀ p, g p ≠ 0 → p.1 ≤ S)
    {q : ℝ × E4} (hq : S < q.1) : H03d_Psi g q = 0 := by
  refine integral_eq_zero_of_ae (Eventually.of_forall fun v => ?_)
  show H03d_K v * g (q + v) = 0
  by_cases hv : 0 < v.1
  · have h : g (q + v) = 0 := by
      by_contra h
      have h1 := hg _ h
      rw [Prod.fst_add] at h1
      linarith
    rw [h, mul_zero]
  · unfold H03d_K
    rw [ite_eq_right hv, zero_mul]

/-- The Gaussian tail of the potential outside twice the spatial support. -/
private lemma H03d_Psi_tail {g : ℝ × E4 → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    {S T ρ : ℝ} (hST : S ≤ T) (_hT : 0 < T) (hρ : 0 < ρ)
    (hs : ∀ p, g p ≠ 0 → p.1 ≤ S ∧ ‖p.2‖ ≤ ρ)
    {q : ℝ × E4} (hq1 : 0 ≤ q.1) (hq2 : 2 * ρ ≤ ‖q.2‖) :
    |H03d_Psi g q| ≤ 2 / ρ ^ 4 * Real.exp (-(‖q.2‖ ^ 2 / (4 * T))) * ∫ p, |g p| := by
  set B := 2 / ρ ^ 4 * Real.exp (-(‖q.2‖ ^ 2 / (4 * T))) with hB
  have hB0 : 0 ≤ B := by positivity
  have hpt : ∀ v, ‖H03d_K v * g (q + v)‖ ≤ B * |g (q + v)| := by
    intro v
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (H03d_K_nonneg v)]
    by_cases h0 : g (q + v) = 0
    · rw [h0, abs_zero, mul_zero, mul_zero]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    obtain ⟨h1, h2⟩ := hs _ h0
    rw [Prod.fst_add] at h1
    rw [Prod.snd_add] at h2
    unfold H03d_K
    split
    case isFalse => exact hB0
    case isTrue hr =>
      have hrT : v.1 ≤ T := by linarith
      have hy : ‖q.2‖ / 2 ≤ ‖v.2‖ := by
        have h3 : ‖q.2‖ ≤ ‖q.2 + v.2‖ + ‖v.2‖ := by
          have := norm_sub_le (q.2 + v.2) v.2
          rwa [add_sub_cancel_right] at this
        linarith
      have hy2 : ‖q.2‖ ^ 2 / 4 ≤ ‖v.2‖ ^ 2 := by
        have h4 := pow_le_pow_left₀ (by positivity) hy 2
        nlinarith [h4]
      have hq3 : 4 * ρ ^ 2 ≤ ‖q.2‖ ^ 2 := by
        have h4 := pow_le_pow_left₀ (by positivity) hq2 2
        nlinarith [h4]
      have hexp : ρ ^ 2 / v.1 + ‖q.2‖ ^ 2 / (4 * T) ≤ 2 * ‖v.2‖ ^ 2 / v.1 := by
        have h5 : ρ ^ 2 / v.1 ≤ ‖q.2‖ ^ 2 / (4 * v.1) := by
          rw [div_le_div_iff₀ hr (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_right hq3 hr.le]
        have h6 : ‖q.2‖ ^ 2 / (4 * T) ≤ ‖q.2‖ ^ 2 / (4 * v.1) := by
          gcongr
        have h7 : ‖q.2‖ ^ 2 / (4 * v.1) + ‖q.2‖ ^ 2 / (4 * v.1) ≤ 2 * ‖v.2‖ ^ 2 / v.1 := by
          have h8 : ‖q.2‖ ^ 2 / (4 * v.1) + ‖q.2‖ ^ 2 / (4 * v.1)
              = (‖q.2‖ ^ 2 / 2) / v.1 := by
            ring
          rw [h8]
          exact div_le_div_of_nonneg_right (by linarith) hr.le
        linarith
      have hu : (v.1 ^ 2)⁻¹ * Real.exp (-(ρ ^ 2 / v.1)) ≤ 2 / ρ ^ 4 := by
        have h9 := Real.quadratic_le_exp_of_nonneg
          (show 0 ≤ ρ ^ 2 / v.1 by positivity)
        have h10 : (ρ ^ 2 / v.1) ^ 2 / 2 ≤ Real.exp (ρ ^ 2 / v.1) := by
          have : 0 ≤ ρ ^ 2 / v.1 := by positivity
          linarith
        rw [Real.exp_neg, ← mul_inv, inv_le_comm₀ (by positivity) (by positivity), inv_div]
        have h11 : ρ ^ 4 / 2 = v.1 ^ 2 * ((ρ ^ 2 / v.1) ^ 2 / 2) := by
          have h12 : v.1 ^ 2 * ((ρ ^ 2 / v.1) ^ 2 / 2) = (v.1 * (ρ ^ 2 / v.1)) ^ 2 / 2 := by
            ring
          rw [h12, mul_div_cancel₀ _ hr.ne']
          ring
        rw [h11]
        exact mul_le_mul_of_nonneg_left h10 (sq_nonneg _)
      calc (v.1 ^ 2)⁻¹ * Real.exp (-(2 * ‖v.2‖ ^ 2 / v.1))
          ≤ (v.1 ^ 2)⁻¹ * (Real.exp (-(ρ ^ 2 / v.1))
              * Real.exp (-(‖q.2‖ ^ 2 / (4 * T)))) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sq_nonneg _))
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by linarith)
        _ = ((v.1 ^ 2)⁻¹ * Real.exp (-(ρ ^ 2 / v.1)))
              * Real.exp (-(‖q.2‖ ^ 2 / (4 * T))) := by ring
        _ ≤ B := mul_le_mul_of_nonneg_right hu (Real.exp_nonneg _)
  have hgi : Integrable (fun p => |g p|) := (hg.integrable_of_hasCompactSupport hc).abs
  have h := norm_integral_le_of_norm_le ((hgi.comp_add_left q).const_mul B)
    (Eventually.of_forall hpt)
  rw [integral_const_mul, integral_add_left_eq_self (fun p => |g p|) q] at h
  exact h

/-! ### The backward heat operator -/

private lemma H03d_partial {g : ℝ × E4 → ℝ} (hg : ContDiff ℝ ∞ g) (t : ℝ) (z e : E4) :
    fderiv ℝ (fun y => g (t, y)) z e = H03d_D (0, e) g (t, z) := by
  have h : HasFDerivAt (fun y : E4 => g (t, y))
      ((fderiv ℝ g (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ E4)) z :=
    (hg.differentiable (by simp) (t, z)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right t z)
  rw [h.fderiv]
  rfl

private lemma H03d_backOp {g : ℝ × E4 → ℝ} (hg : ContDiff ℝ ∞ g) (p : ℝ × E4) :
    backOp g p = -(H03d_D (1, 0) g p)
      - (∑ i : Fin 4, H03d_D (H03d_e i) (H03d_D (H03d_e i) g) p) / 8 := by
  have h1 : deriv (fun s => g (s, p.2)) p.1 = H03d_D (1, 0) g p := by
    have h : HasDerivAt (fun s => g (s, p.2)) (fderiv ℝ g (p.1, p.2) (1, 0)) p.1 :=
      (hg.differentiable (by simp) (p.1, p.2)).hasFDerivAt.comp_hasDerivAt
        (f := fun s => (s, p.2)) p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    exact h.deriv
  have h2 : Laplacian.laplacian (fun z => g (p.1, z)) p.2
      = ∑ i : Fin 4, H03d_D (H03d_e i) (H03d_D (H03d_e i) g) p := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin 4) ℝ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      EuclideanSpace.basisFun_apply]
    have hh : ContDiff ℝ ∞ (fun z : E4 => g (p.1, z)) := hg.comp (contDiff_prodMk_right p.1)
    have hd : DifferentiableAt ℝ (fderiv ℝ (fun z : E4 => g (p.1, z))) p.2 :=
      (hh.fderiv_right (m := ∞) le_rfl).differentiable (by simp) _
    have h3 : fderiv ℝ (fun z => fderiv ℝ (fun y : E4 => g (p.1, y)) z
          (EuclideanSpace.single i 1)) p.2 (EuclideanSpace.single i 1)
        = fderiv ℝ (fderiv ℝ (fun z : E4 => g (p.1, z))) p.2 (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) := by
      rw [fderiv_clm_apply hd (differentiableAt_const _)]
      simp
    rw [← h3]
    have h4 : (fun z => fderiv ℝ (fun y : E4 => g (p.1, y)) z (EuclideanSpace.single i 1))
        = fun z => H03d_D (H03d_e i) g (p.1, z) := by
      funext z
      exact H03d_partial hg p.1 z _
    rw [h4, H03d_partial (H03d_D_smooth hg _)]
    rfl
  unfold backOp
  rw [h1, h2]

private lemma H03d_backOp_cont {g : ℝ × E4 → ℝ} (hg : ContDiff ℝ ∞ g) : Continuous (backOp g) := by
  have h : backOp g = fun p => -(H03d_D (1, 0) g p)
      - (∑ i : Fin 4, H03d_D (H03d_e i) (H03d_D (H03d_e i) g) p) / 8 := by
    funext p
    exact H03d_backOp hg p
  rw [h]
  exact (H03d_D_smooth hg _).continuous.neg.sub
    ((continuous_finsetSum _ fun i _ =>
      (H03d_D_smooth (H03d_D_smooth hg _) _).continuous).div_const 8)

private lemma H03d_backOp_supp {g : ℝ × E4 → ℝ} (hg : ContDiff ℝ ∞ g) :
    tsupport (backOp g) ⊆ tsupport g := by
  refine closure_minimal (fun p hp => ?_) (isClosed_tsupport g)
  by_contra h
  have h1 : ∀ w, H03d_D w g p = 0 := fun w =>
    image_eq_zero_of_notMem_tsupport fun h' => h (H03d_D_supp w h')
  have h2 : ∀ w, H03d_D w (H03d_D w g) p = 0 := fun w =>
    image_eq_zero_of_notMem_tsupport fun h' => h (H03d_D_supp w (H03d_D_supp w h'))
  apply hp
  rw [H03d_backOp hg]
  simp [h1, h2]

private lemma H03d_backOp_Psi {g : ℝ × E4 → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (p : ℝ × E4) : backOp (H03d_Psi g) p = H03d_Psi (backOp g) p := by
  have h1 : ∀ i : Fin 4, H03d_D (H03d_e i) (H03d_D (H03d_e i) (H03d_Psi g))
      = H03d_Psi (H03d_D (H03d_e i) (H03d_D (H03d_e i) g)) := by
    intro i
    rw [H03d_D_Psi hg hc, H03d_D_Psi (H03d_D_smooth hg _) (H03d_D_compact hc _)]
  rw [H03d_backOp (H03d_Psi_smooth hg hc), H03d_D_Psi hg hc]
  simp only [h1]
  have hi1 := H03d_Psi_integrable (H03d_D_smooth hg (1, 0)).continuous
    (H03d_D_compact hc (1, 0)) p
  have hi2 : ∀ i : Fin 4, Integrable (fun v => H03d_K v
      * H03d_D (H03d_e i) (H03d_D (H03d_e i) g) (p + v)) := fun i =>
    H03d_Psi_integrable (H03d_D_smooth (H03d_D_smooth hg _) _).continuous
      (H03d_D_compact (H03d_D_compact hc _) _) p
  unfold H03d_Psi
  have h2 : ∀ v, H03d_K v * backOp g (p + v)
      = -(H03d_K v * H03d_D (1, 0) g (p + v))
        - (∑ i : Fin 4, H03d_K v * H03d_D (H03d_e i) (H03d_D (H03d_e i) g) (p + v)) / 8 := by
    intro v
    rw [H03d_backOp hg, ← Finset.mul_sum]
    ring
  have hn : Integrable (fun v => -(H03d_K v * H03d_D (1, 0) g (p + v))) := hi1.neg
  have hsum : Integrable (fun v => ∑ i : Fin 4,
      H03d_K v * H03d_D (H03d_e i) (H03d_D (H03d_e i) g) (p + v)) :=
    integrable_finsetSum _ fun i _ => hi2 i
  rw [integral_congr_ae (Eventually.of_forall h2), integral_sub hn (hsum.div_const 8),
    integral_neg, integral_div, integral_finsetSum _ fun i _ => hi2 i]

/-! ### The heat equation of the potential -/

private lemma H03d_F_cont {g : ℝ × E4 → ℝ} (hg : Continuous g) {B : ℝ} (hB : ∀ p, |g p| ≤ B)
    (q : ℝ × E4) :
    Continuous (fun r : ℝ => ∫ z, H03d_G z * g (q.1 + r, q.2 + Real.sqrt r • z)) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hcont : ∀ r : ℝ, Continuous (fun z : E4 => g (q.1 + r, q.2 + Real.sqrt r • z)) :=
    fun r => hg.comp (continuous_const.prodMk
      (continuous_const.add (by fun_prop)))
  refine continuous_of_dominated (bound := fun z => B * H03d_G z)
    (fun r => (H03d_G_cont.mul (hcont r)).aestronglyMeasurable)
    (fun r => Eventually.of_forall fun z => ?_) (H03d_G_int.const_mul B)
    (Eventually.of_forall fun z => ?_)
  · have hG : 0 ≤ H03d_G z := Real.exp_nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hG, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB _) hG
  · exact continuous_const.mul (hg.comp ((continuous_const.add continuous_id).prodMk
      (continuous_const.add (Real.continuous_sqrt.smul continuous_const))))

/-- Gaussian integration by parts in one direction. -/
private lemma H03d_ibp {u : E4 → ℝ} (hu : Differentiable ℝ u) (i : Fin 4)
    (hu' : Continuous (fun z => fderiv ℝ u z (EuclideanSpace.single i 1))) {B : ℝ}
    (hB : ∀ z, |u z| ≤ B) (hB' : ∀ z, |fderiv ℝ u z (EuclideanSpace.single i 1)| ≤ B) :
    4 * ∫ z, H03d_G z * (z i * u z)
      = ∫ z, H03d_G z * fderiv ℝ u z (EuclideanSpace.single i 1) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hG : ∀ z : E4, HasFDerivAt H03d_G
      (H03d_G z • -((2 : ℝ) • ((2 : ℕ) • innerSL ℝ z))) z := by
    intro z
    have h := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (2 : ℝ)).neg.exp
    exact h
  have hGd : ∀ z : E4, fderiv ℝ H03d_G z (EuclideanSpace.single i 1)
      = H03d_G z * (-4 * z i) := by
    intro z
    rw [(hG z).fderiv]
    have h : inner ℝ z (EuclideanSpace.single i (1 : ℝ)) = z i := by
      rw [EuclideanSpace.inner_single_right]
      simp
    show H03d_G z * -((2 : ℝ) * ((2 : ℕ) • inner ℝ z (EuclideanSpace.single i (1 : ℝ))))
      = H03d_G z * (-4 * z i)
    rw [h, nsmul_eq_mul]
    push_cast
    ring
  have hzi : ∀ z : E4, |z i| ≤ ‖z‖ := fun z => by
    have := PiLp.norm_apply_le z i
    rwa [Real.norm_eq_abs] at this
  have hzc : Continuous (fun z : E4 => z i) := PiLp.continuous_apply 2 _ i
  have hi1 : Integrable (fun z => fderiv ℝ u z (EuclideanSpace.single i 1) * H03d_G z) := by
    simpa only [mul_comm] using H03d_G_bdd hu' hB'
  have hi2 : Integrable (fun z => u z * fderiv ℝ H03d_G z (EuclideanSpace.single i 1)) := by
    have h : Integrable (fun z : E4 => H03d_G z * (-4 * (z i * u z))) := by
      refine H03d_G_mul (continuous_const.mul (hzc.mul hu.continuous)) (C := 4 * B)
        (by positivity) fun z => ?_
      rw [abs_mul, abs_mul, show |(-4 : ℝ)| = 4 by norm_num]
      have h1 : |z i| * |u z| ≤ (1 + ‖z‖) * B :=
        mul_le_mul ((hzi z).trans (by linarith)) (hB z) (abs_nonneg _) (by positivity)
      nlinarith [h1]
    refine h.congr (Eventually.of_forall fun z => ?_)
    show H03d_G z * (-4 * (z i * u z)) = u z * fderiv ℝ H03d_G z (EuclideanSpace.single i 1)
    rw [hGd]
    ring
  have hi3 : Integrable (fun z => u z * H03d_G z) := by
    simpa only [mul_comm] using H03d_G_bdd hu.continuous hB
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E4))
    (f := u) (g := H03d_G) (v := EuclideanSpace.single i 1) hi1 hi2 hi3
    (fun z _ => hu z) (fun z _ => (hG z).differentiableAt)
  have h1 : ∀ z, u z * fderiv ℝ H03d_G z (EuclideanSpace.single i 1)
      = -4 * (H03d_G z * (z i * u z)) := by
    intro z
    rw [hGd]
    ring
  have h2 : ∀ z, fderiv ℝ u z (EuclideanSpace.single i 1) * H03d_G z
      = H03d_G z * fderiv ℝ u z (EuclideanSpace.single i 1) := fun z => mul_comm _ _
  rw [integral_congr_ae (Eventually.of_forall h1), integral_const_mul,
    integral_congr_ae (Eventually.of_forall h2)] at h
  linarith

private lemma H03d_F_deriv {φ : ℝ × E4 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (q : ℝ × E4) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r : ℝ => ∫ z, H03d_G z * φ (q.1 + r, q.2 + Real.sqrt r • z))
      (-∫ z, H03d_G z * backOp φ (q.1 + r, q.2 + Real.sqrt r • z)) r := by
  obtain ⟨B0, hB0⟩ := hc.exists_bound_of_continuous hφ.continuous
  obtain ⟨B1, hB1⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hφ.continuous_fderiv (by simp))
  have hB1' : 0 ≤ B1 := (norm_nonneg _).trans (hB1 0)
  set a : ℝ → E4 → ℝ × E4 := fun s z => (q.1 + s, q.2 + Real.sqrt s • z) with ha
  have hac : ∀ s, Continuous (a s) := fun s =>
    continuous_const.prodMk (continuous_const.add (by fun_prop))
  set F' : ℝ → E4 → ℝ := fun s z =>
    H03d_G z * fderiv ℝ φ (a s z) (1, (1 / (2 * Real.sqrt s)) • z) with hF'
  have hF'c : ∀ s, Continuous (F' s) := fun s =>
    H03d_G_cont.mul (((hφ.continuous_fderiv (by simp)).comp (hac s)).clm_apply
      (continuous_const.prodMk (by fun_prop)))
  set κ := 1 / (2 * Real.sqrt (r / 2)) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hbound : ∀ z : E4, ∀ s ∈ Set.Ioi (r / 2),
      ‖F' s z‖ ≤ 2 * (B1 * (1 + κ)) * Real.exp (-1 * ‖z‖ ^ 2) := by
    intro z s hs
    have hs' : r / 2 < s := hs
    have hs0 : 0 < s := lt_trans (by positivity) hs'
    refine H03d_G_bound (C := B1 * (1 + κ)) (by positivity) z ?_
    have h1 : 1 / (2 * Real.sqrt s) ≤ κ := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs'.le) two_pos.le
    have h2 : ‖((1 : ℝ), (1 / (2 * Real.sqrt s)) • z)‖ ≤ (1 + κ) * (1 + ‖z‖) := by
      have hz := norm_nonneg z
      have h3 : ‖(1 / (2 * Real.sqrt s)) • z‖ ≤ κ * ‖z‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right h1 hz
      rw [Prod.norm_def]
      refine max_le ?_ (h3.trans ?_)
      · show ‖(1 : ℝ)‖ ≤ (1 + κ) * (1 + ‖z‖)
        rw [norm_one]
        nlinarith [mul_nonneg hκ0 hz]
      · nlinarith [mul_nonneg hκ0 hz]
    calc |fderiv ℝ φ (a s z) (1, (1 / (2 * Real.sqrt s)) • z)|
        ≤ ‖fderiv ℝ φ (a s z)‖ * ‖((1 : ℝ), (1 / (2 * Real.sqrt s)) • z)‖ := by
          rw [← Real.norm_eq_abs]
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ B1 * ((1 + κ) * (1 + ‖z‖)) := mul_le_mul (hB1 _) h2 (norm_nonneg _) hB1'
      _ = B1 * (1 + κ) * (1 + ‖z‖) := by ring
  have hdiff : ∀ z : E4, ∀ s ∈ Set.Ioi (r / 2),
      HasDerivAt (fun s => H03d_G z * φ (a s z)) (F' s z) s := by
    intro z s hs
    have hs0 : 0 < s := lt_trans (by positivity : (0 : ℝ) < r / 2) hs
    have h1 : HasDerivAt (fun s => a s z) (1, (1 / (2 * Real.sqrt s)) • z) s :=
      ((hasDerivAt_id s).const_add q.1).prodMk
        (((Real.hasDerivAt_sqrt hs0.ne').smul_const z).const_add q.2)
    exact ((hφ.differentiable (by simp) (a s z)).hasFDerivAt.comp_hasDerivAt
      (f := fun s => a s z) s h1).const_mul (H03d_G z)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure E4)) (F := fun s z => H03d_G z * φ (a s z)) (F' := F') (x₀ := r)
    (s := Set.Ioi (r / 2)) (bound := fun z => 2 * (B1 * (1 + κ)) * Real.exp (-1 * ‖z‖ ^ 2))
    (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall fun s =>
      (H03d_G_cont.mul (hφ.continuous.comp (hac s))).aestronglyMeasurable)
    (H03d_G_bdd (hφ.continuous.comp (hac r)) (C := B0) fun z => hB0 _)
    (hF'c r).aestronglyMeasurable (Eventually.of_forall hbound)
    ((H03d_gauss (b := 1) one_pos).const_mul _) (Eventually.of_forall hdiff)
  refine hmain.2.congr_deriv ?_
  -- integration by parts in the space variables
  have hD : ∀ w, ∃ B, ∀ p, |H03d_D w φ p| ≤ B := fun w =>
    (H03d_D_compact hc w).exists_bound_of_continuous (H03d_D_smooth hφ w).continuous
  have hDD : ∀ w, ∃ B, ∀ p, |H03d_D w (H03d_D w φ) p| ≤ B := fun w =>
    (H03d_D_compact (H03d_D_compact hc w) w).exists_bound_of_continuous
      (H03d_D_smooth (H03d_D_smooth hφ w) w).continuous
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have hI1 : Integrable (fun z => H03d_G z * H03d_D (1, 0) φ (a r z)) := by
    obtain ⟨B, hB⟩ := hD (1, 0)
    exact H03d_G_bdd ((H03d_D_smooth hφ _).continuous.comp (hac r)) (C := B) fun z => hB _
  have hI2 : ∀ i : Fin 4, Integrable (fun z => H03d_G z * (z i * H03d_D (H03d_e i) φ (a r z))) := by
    intro i
    obtain ⟨B, hB⟩ := hD (H03d_e i)
    have hB' : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    refine H03d_G_mul ((PiLp.continuous_apply 2 _ i).mul
      ((H03d_D_smooth hφ _).continuous.comp (hac r))) hB' fun z => ?_
    rw [abs_mul, mul_comm B]
    have h1 : |z i| ≤ 1 + ‖z‖ := by
      have := PiLp.norm_apply_le z i
      rw [Real.norm_eq_abs] at this
      linarith
    exact mul_le_mul h1 (hB _) (abs_nonneg _) (by positivity)
  have hI3 : ∀ i : Fin 4, Integrable (fun z => H03d_G z
      * H03d_D (H03d_e i) (H03d_D (H03d_e i) φ) (a r z)) := by
    intro i
    obtain ⟨B, hB⟩ := hDD (H03d_e i)
    exact H03d_G_bdd ((H03d_D_smooth (H03d_D_smooth hφ _) _).continuous.comp (hac r)) (C := B)
      fun z => hB _
  have hibp : ∀ i : Fin 4, 4 * ∫ z, H03d_G z * (z i * H03d_D (H03d_e i) φ (a r z))
      = Real.sqrt r * ∫ z, H03d_G z * H03d_D (H03d_e i) (H03d_D (H03d_e i) φ) (a r z) := by
    intro i
    set g := H03d_D (H03d_e i) φ with hg
    have hgs : ContDiff ℝ ∞ g := H03d_D_smooth hφ _
    have hu : ∀ z : E4, HasFDerivAt (fun z => g (a r z))
        ((fderiv ℝ g (a r z)).comp ((0 : E4 →L[ℝ] ℝ).prod
          (Real.sqrt r • ContinuousLinearMap.id ℝ E4))) z := by
      intro z
      have h1 : HasFDerivAt (fun z => a r z) ((0 : E4 →L[ℝ] ℝ).prod
          (Real.sqrt r • ContinuousLinearMap.id ℝ E4)) z :=
        (hasFDerivAt_const (q.1 + r) z).prodMk
          (((hasFDerivAt_id z).const_smul (Real.sqrt r)).const_add q.2)
      exact (hgs.differentiable (by simp) (a r z)).hasFDerivAt.comp z h1
    have hud : ∀ z : E4, fderiv ℝ (fun z => g (a r z)) z (EuclideanSpace.single i 1)
        = Real.sqrt r * H03d_D (H03d_e i) g (a r z) := by
      intro z
      rw [(hu z).fderiv]
      have h1 : ((0 : E4 →L[ℝ] ℝ).prod (Real.sqrt r • ContinuousLinearMap.id ℝ E4))
          (EuclideanSpace.single i 1) = Real.sqrt r • H03d_e i := by
        unfold H03d_e
        rw [Prod.smul_mk, smul_zero]
        rfl
      rw [ContinuousLinearMap.comp_apply, h1, map_smul, smul_eq_mul]
      rfl
    obtain ⟨B, hB⟩ := hD (H03d_e i)
    obtain ⟨B', hB'⟩ := hDD (H03d_e i)
    have h := H03d_ibp (u := fun z => g (a r z)) (fun z => (hu z).differentiableAt) i
      (by
        simp only [hud]
        exact continuous_const.mul ((H03d_D_smooth hgs _).continuous.comp (hac r)))
      (B := max B (Real.sqrt r * B'))
      (fun z => (hB _).trans (le_max_left _ _))
      (fun z => by
        rw [hud, abs_mul, abs_of_pos hsr]
        exact (mul_le_mul_of_nonneg_left (hB' _) hsr.le).trans (le_max_right _ _))
    rw [h, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show H03d_G z * fderiv ℝ (fun z => g (a r z)) z (EuclideanSpace.single i 1)
      = Real.sqrt r * (H03d_G z * H03d_D (H03d_e i) g (a r z))
    rw [hud]
    ring
  have hsplit : ∀ z, F' r z = H03d_G z * H03d_D (1, 0) φ (a r z)
      + ∑ i : Fin 4, (1 / (2 * Real.sqrt r))
          * (H03d_G z * (z i * H03d_D (H03d_e i) φ (a r z))) := by
    intro z
    have h1 : ((1 : ℝ), (1 / (2 * Real.sqrt r)) • z)
        = (1, 0) + ∑ i : Fin 4, ((1 / (2 * Real.sqrt r)) * z i) • H03d_e i := by
      have h2 : ∑ i : Fin 4, z i • EuclideanSpace.single i (1 : ℝ) = z := by
        have h3 := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr z
        simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using h3
      refine Prod.ext ?_ ?_
      · simp [H03d_e, Prod.fst_sum]
      · simp only [H03d_e, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, zero_add, mul_smul]
        rw [← Finset.smul_sum, h2]
    show H03d_G z * fderiv ℝ φ (a r z) (1, (1 / (2 * Real.sqrt r)) • z) = _
    rw [h1, map_add, map_sum, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    unfold H03d_D
    ring
  have hpde : ∀ z, H03d_G z * backOp φ (a r z)
      = -(H03d_G z * H03d_D (1, 0) φ (a r z))
        - (∑ i : Fin 4, H03d_G z * H03d_D (H03d_e i) (H03d_D (H03d_e i) φ) (a r z)) / 8 := by
    intro z
    rw [H03d_backOp hφ, ← Finset.mul_sum]
    ring
  have hrhs : ∫ z, H03d_G z * backOp φ (a r z)
      = -(∫ z, H03d_G z * H03d_D (1, 0) φ (a r z))
        - (∑ i : Fin 4, ∫ z, H03d_G z
            * H03d_D (H03d_e i) (H03d_D (H03d_e i) φ) (a r z)) / 8 := by
    have hn : Integrable (fun z => -(H03d_G z * H03d_D (1, 0) φ (a r z))) := hI1.neg
    have hsum : Integrable (fun z => ∑ i : Fin 4,
        H03d_G z * H03d_D (H03d_e i) (H03d_D (H03d_e i) φ) (a r z)) :=
      integrable_finsetSum _ fun i _ => hI3 i
    rw [integral_congr_ae (Eventually.of_forall hpde), integral_sub hn (hsum.div_const 8),
      integral_neg, integral_div, integral_finsetSum _ fun i _ => hI3 i]
  have hlhs : ∫ z, F' r z = (∫ z, H03d_G z * H03d_D (1, 0) φ (a r z))
      + (∑ i : Fin 4, ∫ z, H03d_G z
            * H03d_D (H03d_e i) (H03d_D (H03d_e i) φ) (a r z)) / 8 := by
    have hsum : Integrable (fun z => ∑ i : Fin 4, (1 / (2 * Real.sqrt r))
        * (H03d_G z * (z i * H03d_D (H03d_e i) φ (a r z)))) :=
      integrable_finsetSum _ fun i _ => (hI2 i).const_mul _
    rw [integral_congr_ae (Eventually.of_forall hsplit), integral_add hI1 hsum,
      integral_finsetSum _ fun i _ => (hI2 i).const_mul _, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    have h := hibp i
    have h2 : ∫ z, H03d_G z * (z i * H03d_D (H03d_e i) φ (a r z))
        = Real.sqrt r * (∫ z, H03d_G z
          * H03d_D (H03d_e i) (H03d_D (H03d_e i) φ) (a r z)) / 4 := by
      linarith
    rw [h2]
    field_simp
    ring
  show ∫ z, F' r z = -∫ z, H03d_G z * backOp φ (a r z)
  rw [hlhs, hrhs]
  ring

/-- The potential of the backward heat operator of a test function gives the function back. -/
private lemma H03d_heat {φ : ℝ × E4 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (q : ℝ × E4) : H03d_Psi (backOp φ) q = H03d_c * φ q := by
  have hbc : Continuous (backOp φ) := H03d_backOp_cont hφ
  have hbs : HasCompactSupport (backOp φ) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (H03d_backOp_supp hφ)
  obtain ⟨B0, hB0⟩ := hc.exists_bound_of_continuous hφ.continuous
  obtain ⟨Bb, hBb⟩ := hbs.exists_bound_of_continuous hbc
  -- a time after which `φ` vanishes
  obtain ⟨M, hM⟩ := (hc.isCompact.image continuous_fst).bddAbove
  have hφ0 : ∀ p : ℝ × E4, M < p.1 → p ∉ tsupport φ := fun p hp h =>
    absurd (hM ⟨p, h, rfl⟩) (not_le.2 hp)
  set N := max (M - q.1 + 1) 1 with hN
  have hN0 : 0 < N := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hNM : ∀ r, N ≤ r → M < q.1 + r := by
    intro r hr
    have := le_trans (le_max_left _ _) hr
    linarith
  set F : ℝ → ℝ := fun r => ∫ z, H03d_G z * φ (q.1 + r, q.2 + Real.sqrt r • z) with hF
  set H : ℝ → ℝ := fun r => ∫ z, H03d_G z * backOp φ (q.1 + r, q.2 + Real.sqrt r • z) with hH
  have hFc : Continuous F := H03d_F_cont hφ.continuous (B := B0) (fun p => hB0 p) q
  have hHc : Continuous H := H03d_F_cont hbc (B := Bb) (fun p => hBb p) q
  have hH0 : ∀ r, N ≤ r → H r = 0 := by
    intro r hr
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    show H03d_G z * backOp φ (q.1 + r, q.2 + Real.sqrt r • z) = 0
    rw [image_eq_zero_of_notMem_tsupport (f := backOp φ)
      (fun h => hφ0 _ (hNM r hr) (H03d_backOp_supp hφ h)), mul_zero]
  have hFN : F N = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    show H03d_G z * φ (q.1 + N, q.2 + Real.sqrt N • z) = 0
    rw [image_eq_zero_of_notMem_tsupport (f := φ) (hφ0 _ (hNM N le_rfl)), mul_zero]
  have hF0 : F 0 = H03d_c * φ q := by
    have h : ∀ z : E4, H03d_G z * φ (q.1 + 0, q.2 + Real.sqrt 0 • z) = H03d_G z * φ q := by
      intro z
      rw [Real.sqrt_zero, zero_smul, add_zero, add_zero]
    show ∫ z, H03d_G z * φ (q.1 + 0, q.2 + Real.sqrt 0 • z) = H03d_c * φ q
    rw [integral_congr_ae (Eventually.of_forall h), integral_mul_const]
    rfl
  have hint : Integrable (fun v => H03d_K v * backOp φ (q + v)) := H03d_Psi_integrable hbc hbs q
  rw [Measure.volume_eq_prod] at hint
  have h1 : H03d_Psi (backOp φ) q
      = ∫ r, ∫ y, H03d_K (r, y) * backOp φ (q + (r, y)) := by
    unfold H03d_Psi
    rw [Measure.volume_eq_prod]
    exact integral_prod _ hint
  have h2 : ∫ r, ∫ y, H03d_K (r, y) * backOp φ (q + (r, y))
      = ∫ r in Set.Ioi 0, ∫ y, H03d_K (r, y) * backOp φ (q + (r, y)) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => ?_).symm
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    show H03d_K (r, y) * backOp φ (q + (r, y)) = 0
    have h : ¬ 0 < r := hr
    unfold H03d_K
    rw [ite_eq_right h, zero_mul]
  have h3 : ∫ r in Set.Ioi 0, ∫ y, H03d_K (r, y) * backOp φ (q + (r, y))
      = ∫ r in Set.Ioi 0, H r := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    exact H03d_scale hr (fun y => backOp φ (q.1 + r, q.2 + y))
  have h4 : ∫ r in Set.Ioi 0, H r = ∫ r in (0 : ℝ)..N, H r := by
    rw [intervalIntegral.integral_of_le hN0.le]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Set.Ioc_subset_Ioi_self fun r hr => ?_
    refine hH0 r (le_of_lt ?_)
    by_contra h
    exact hr.2 ⟨hr.1, not_lt.1 h⟩
  have h5 : ∫ r in (0 : ℝ)..N, -(H r) = F N - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hN0.le hFc.continuousOn
      (fun r hr => H03d_F_deriv hφ hc q hr.1) (hHc.neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg, hFN, hF0] at h5
  rw [h1, h2, h3, h4]
  linarith

/-! ### The cut-off -/

private lemma H03d_D_space {u : E4 → ℝ} (hu : ContDiff ℝ ∞ u) (R : ℝ) (e : E4) :
    H03d_D (0, e) (fun p => u (R⁻¹ • p.2))
      = fun p => R⁻¹ * fderiv ℝ u (R⁻¹ • p.2) e := by
  funext p
  have h : HasFDerivAt (fun p : ℝ × E4 => u (R⁻¹ • p.2))
      ((fderiv ℝ u (R⁻¹ • p.2)).comp (R⁻¹ • ContinuousLinearMap.snd ℝ ℝ E4)) p :=
    (hu.differentiable (by simp) (R⁻¹ • p.2)).hasFDerivAt.comp p
      ((ContinuousLinearMap.snd ℝ ℝ E4).hasFDerivAt.const_smul R⁻¹)
  unfold H03d_D
  rw [h.fderiv, ContinuousLinearMap.comp_apply]
  show fderiv ℝ u (R⁻¹ • p.2) (R⁻¹ • e) = R⁻¹ * fderiv ℝ u (R⁻¹ • p.2) e
  rw [map_smul, smul_eq_mul]

private lemma H03d_D_mul {a b : ℝ × E4 → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (w : ℝ × E4) : H03d_D w (fun p => a p * b p)
      = fun p => a p * H03d_D w b p + b p * H03d_D w a p := by
  funext p
  unfold H03d_D
  rw [fderiv_fun_mul (ha.differentiable (by simp) p) (hb.differentiable (by simp) p)]
  rfl

private lemma H03d_D_add {a b : ℝ × E4 → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (w : ℝ × E4) : H03d_D w (fun p => a p + b p)
      = fun p => H03d_D w a p + H03d_D w b p := by
  funext p
  unfold H03d_D
  rw [fderiv_fun_add (ha.differentiable (by simp) p) (hb.differentiable (by simp) p)]
  rfl

/-- The backward heat operator of a space cut-off times a function. -/
private lemma H03d_backOp_cut {u : E4 → ℝ} (hu : ContDiff ℝ ∞ u) {Φ : ℝ × E4 → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (R : ℝ) (p : ℝ × E4) :
    backOp (fun p => u (R⁻¹ • p.2) * Φ p) p
      = u (R⁻¹ • p.2) * backOp Φ p
        - (∑ i : Fin 4,
            (2 * (R⁻¹ * fderiv ℝ u (R⁻¹ • p.2) (EuclideanSpace.single i 1))
                * H03d_D (H03d_e i) Φ p
              + Φ p * (R⁻¹ * (R⁻¹ * fderiv ℝ (fun x => fderiv ℝ u x (EuclideanSpace.single i 1))
                  (R⁻¹ • p.2) (EuclideanSpace.single i 1))))) / 8 := by
  have hX : ContDiff ℝ ∞ (fun p : ℝ × E4 => u (R⁻¹ • p.2)) :=
    hu.comp (contDiff_snd.const_smul R⁻¹)
  have hT : H03d_D (1, 0) (fun p : ℝ × E4 => u (R⁻¹ • p.2)) p = 0 := by
    have h : HasFDerivAt (fun p : ℝ × E4 => u (R⁻¹ • p.2))
        ((fderiv ℝ u (R⁻¹ • p.2)).comp (R⁻¹ • ContinuousLinearMap.snd ℝ ℝ E4)) p :=
      (hu.differentiable (by simp) (R⁻¹ • p.2)).hasFDerivAt.comp p
        ((ContinuousLinearMap.snd ℝ ℝ E4).hasFDerivAt.const_smul R⁻¹)
    unfold H03d_D
    rw [h.fderiv, ContinuousLinearMap.comp_apply]
    show fderiv ℝ u (R⁻¹ • p.2) (R⁻¹ • (0 : E4)) = 0
    rw [smul_zero, map_zero]
  have h2 : ∀ i : Fin 4, H03d_D (H03d_e i) (H03d_D (H03d_e i)
        (fun p : ℝ × E4 => u (R⁻¹ • p.2) * Φ p)) p
      = u (R⁻¹ • p.2) * H03d_D (H03d_e i) (H03d_D (H03d_e i) Φ) p
        + (2 * (R⁻¹ * fderiv ℝ u (R⁻¹ • p.2) (EuclideanSpace.single i 1))
              * H03d_D (H03d_e i) Φ p
            + Φ p * (R⁻¹ * (R⁻¹ * fderiv ℝ
                (fun x => fderiv ℝ u x (EuclideanSpace.single i 1))
                (R⁻¹ • p.2) (EuclideanSpace.single i 1)))) := by
    intro i
    set X : ℝ × E4 → ℝ := fun p => u (R⁻¹ • p.2) with hXd
    set du : E4 → ℝ := fun x => fderiv ℝ u x (EuclideanSpace.single i 1) with hdu
    have hdus : ContDiff ℝ ∞ du := (hu.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    have h1 : H03d_D (H03d_e i) X = fun p => R⁻¹ * du (R⁻¹ • p.2) := H03d_D_space hu R _
    have h3 : H03d_D (H03d_e i) (H03d_D (H03d_e i) X) p
        = R⁻¹ * (R⁻¹ * fderiv ℝ du (R⁻¹ • p.2) (EuclideanSpace.single i 1)) := by
      rw [h1]
      have h5 := congrFun (H03d_D_space (u := fun x => R⁻¹ * du x) (contDiff_const.mul hdus) R
        (EuclideanSpace.single i 1)) p
      refine h5.trans ?_
      rw [fderiv_const_mul (hdus.differentiable (by simp) _)]
      rfl
    have hXs : ContDiff ℝ ∞ X := hX
    rw [H03d_D_mul hXs hΦ, H03d_D_add (a := fun p => X p * H03d_D (H03d_e i) Φ p)
        (b := fun p => Φ p * H03d_D (H03d_e i) X p)
        (hXs.mul (H03d_D_smooth hΦ _)) (hΦ.mul (H03d_D_smooth hXs _)),
      H03d_D_mul hXs (H03d_D_smooth hΦ _), H03d_D_mul hΦ (H03d_D_smooth hXs _)]
    dsimp only
    rw [h3, h1]
    dsimp only [hXd]
    ring
  have hT2 : H03d_D (1, 0) (fun p : ℝ × E4 => u (R⁻¹ • p.2) * Φ p) p
      = u (R⁻¹ • p.2) * H03d_D (1, 0) Φ p := by
    rw [H03d_D_mul hX hΦ]
    dsimp only
    rw [hT, mul_zero, add_zero]
  rw [H03d_backOp (g := fun p => u (R⁻¹ • p.2) * Φ p) (hX.mul hΦ), H03d_backOp hΦ, hT2]
  simp only [h2]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private lemma H03d_zero {T : ℝ} (hT : 0 < T) {f : ℝ × E4 → ℝ} (hf : Measurable f)
    (hf0 : ∀ p, 0 ≤ f p) {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hmass : ∀ R : ℝ, 1 ≤ R →
      ∫⁻ p in Set.Ioo 0 T ×ˢ Metric.closedBall (0 : E4) R, ENNReal.ofReal (f p) ≤
        ENNReal.ofReal (C * R ^ k))
    (hsub : ∀ ψ : ℝ × E4 → ℝ, HeatTest ψ → (∀ p : ℝ × E4, T ≤ p.1 → ψ p = 0) →
      ∫ p in Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set E4), f p * backOp ψ p ≤ 0)
    {φ : ℝ × E4 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ0 : ∀ p, 0 ≤ φ p) {a S ρ : ℝ} (_ha : 0 < a)
    (hS : S < T) (hρ : 0 < ρ)
    (hsupp : ∀ p, φ p ≠ 0 → p ∈ Set.Icc a S ×ˢ Metric.closedBall (0 : E4) ρ) :
    ∀ᵐ p ∂volume.restrict (Set.Ioo 0 T ×ˢ (Set.univ : Set E4)), f p * φ p = 0 := by
  have hbox : IsCompact (Set.Icc a S ×ˢ Metric.closedBall (0 : E4) ρ) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hts : tsupport φ ⊆ Set.Icc a S ×ˢ Metric.closedBall (0 : E4) ρ :=
    closure_minimal (fun p hp => hsupp p hp) hbox.isClosed
  have hc : HasCompactSupport φ := hbox.of_isClosed_subset (isClosed_tsupport _) hts
  have hgs : ∀ g : ℝ × E4 → ℝ, tsupport g ⊆ tsupport φ → ∀ p, g p ≠ 0 → p.1 ≤ S ∧ ‖p.2‖ ≤ ρ := by
    intro g hg p hp
    have h := hts (hg (subset_tsupport g hp))
    exact ⟨h.1.2, mem_closedBall_zero_iff.1 h.2⟩
  set Φ := H03d_Psi φ with hΦ
  have hΦs : ContDiff ℝ ∞ Φ := H03d_Psi_smooth hφ hc
  have hΦ0 : ∀ p : ℝ × E4, S < p.1 → Φ p = 0 := fun p hp =>
    H03d_Psi_zero (fun q hq => (hgs φ subset_rfl q hq).1) hp
  set θ : ContDiffBump (0 : ℝ) := ⟨T + 1, T + 2, by linarith, by linarith⟩ with hθ
  set χ : ContDiffBump (0 : E4) := ⟨1, 2, one_pos, one_lt_two⟩ with hχ
  set u : E4 → ℝ := ⇑χ with hu
  have hus : ContDiff ℝ ∞ u := χ.contDiff
  have huc : HasCompactSupport u := χ.hasCompactSupport
  set du : Fin 4 → E4 → ℝ := fun i x => fderiv ℝ u x (EuclideanSpace.single i 1) with hdu
  set ddu : Fin 4 → E4 → ℝ := fun i x => fderiv ℝ (du i) x (EuclideanSpace.single i 1) with hddu
  have hdus : ∀ i, ContDiff ℝ ∞ (du i) := fun i =>
    (hus.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have hduc : ∀ i, HasCompactSupport (du i) := fun i => huc.fderiv_apply ℝ _
  have hdB : ∀ i, ∃ B, ∀ x, ‖du i x‖ ≤ B := fun i =>
    (hduc i).exists_bound_of_continuous (hdus i).continuous
  have hddB : ∀ i, ∃ B, ∀ x, ‖ddu i x‖ ≤ B := fun i =>
    ((hduc i).fderiv_apply ℝ _).exists_bound_of_continuous
      (((hdus i).fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const).continuous
  choose B1 hB1 using hdB
  choose B2 hB2 using hddB
  have hB1' : ∀ i, 0 ≤ B1 i := fun i => (norm_nonneg _).trans (hB1 i 0)
  have hB2' : ∀ i, 0 ≤ B2 i := fun i => (norm_nonneg _).trans (hB2 i 0)
  set A0 : ℝ := ∫ p, |φ p| with hA0
  set A1 : Fin 4 → ℝ := fun i => ∫ p, |H03d_D (H03d_e i) φ p| with hA1
  have hA00 : 0 ≤ A0 := integral_nonneg fun _ => abs_nonneg _
  have hA10 : ∀ i, 0 ≤ A1 i := fun i => integral_nonneg fun _ => abs_nonneg _
  set K0 : ℝ := (∑ i : Fin 4, (2 * B1 i * A1 i + A0 * B2 i)) * (2 / ρ ^ 4) / 8 with hK0
  have hK00 : 0 ≤ K0 := by
    have : 0 ≤ ∑ i : Fin 4, (2 * B1 i * A1 i + A0 * B2 i) :=
      Finset.sum_nonneg fun i _ => add_nonneg
        (mul_nonneg (mul_nonneg two_pos.le (hB1' i)) (hA10 i)) (mul_nonneg hA00 (hB2' i))
    positivity
  set U : Set (ℝ × E4) := Set.Ioo 0 T ×ˢ Set.univ with hU
  have hUm : MeasurableSet U := measurableSet_Ioo.prod MeasurableSet.univ
  have hfi : ∀ R : ℝ, 1 ≤ R →
      IntegrableOn f (Set.Ioo 0 T ×ˢ Metric.closedBall (0 : E4) R) ∧
      ∫ p in Set.Ioo 0 T ×ˢ Metric.closedBall (0 : E4) R, f p ≤ C * R ^ k := by
    intro R hR
    have hCR : 0 ≤ C * R ^ k := mul_nonneg hC (pow_nonneg (zero_le_one.trans hR) _)
    refine ⟨⟨hf.aestronglyMeasurable, ?_⟩, ?_⟩
    · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf0)]
      exact lt_of_le_of_lt (hmass R hR) ENNReal.ofReal_lt_top
    · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf0) hf.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal hCR (hmass R hR)
  -- `f φ` is integrable on `U`
  obtain ⟨Bφ, hBφ⟩ := hc.exists_bound_of_continuous hφ.continuous
  have hfφ : IntegrableOn (fun p => f p * φ p) U := by
    set R := max ρ 1 with hR
    have hR1 : 1 ≤ R := le_max_right _ _
    have h : IntegrableOn (fun p => f p * φ p) (Set.Ioo 0 T ×ˢ Metric.closedBall (0 : E4) R) :=
      (hfi R hR1).1.mul_bdd (c := Bφ) hφ.continuous.aestronglyMeasurable
        (Eventually.of_forall hBφ)
    refine h.of_forall_sdiff_eq_zero hUm fun p hp => ?_
    have h0 : φ p = 0 := by
      by_contra h0
      refine hp.2 ⟨hp.1.1, ?_⟩
      exact Metric.closedBall_subset_closedBall (le_max_left _ _) (hsupp p h0).2
    rw [h0, mul_zero]
  -- the inequality at radius `R`
  have hkey : ∀ R : ℝ, max 1 (2 * ρ) ≤ R →
      H03d_c * ∫ p in U, f p * φ p
        ≤ K0 * Real.exp (-(R ^ 2 / (4 * T))) * (C * (2 * R) ^ k) := by
    intro R hR
    have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hR
    have hRρ : 2 * ρ ≤ R := le_trans (le_max_right _ _) hR
    have hR0 : 0 < R := lt_of_lt_of_le one_pos hR1
    have hRi : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
    have hRi0 : 0 ≤ R⁻¹ := inv_nonneg.2 hR0.le
    have hnR : ∀ x : E4, ‖R⁻¹ • x‖ = ‖x‖ / R := by
      intro x
      rw [norm_smul, Real.norm_of_nonneg hRi0, inv_mul_eq_div]
    set w : ℝ × E4 → ℝ := fun p => u (R⁻¹ • p.2) * Φ p with hw
    set ψ : ℝ × E4 → ℝ := fun p => θ p.1 * w p with hψ
    have hws : ContDiff ℝ ∞ w := (hus.comp (contDiff_snd.const_smul R⁻¹)).mul hΦs
    have hψs : ContDiff ℝ ∞ ψ := (θ.contDiff.comp contDiff_fst).mul hws
    have hψ0 : ∀ p : ℝ × E4, S < p.1 → ψ p = 0 := by
      intro p hp
      simp only [hψ, hw, hΦ0 p hp, mul_zero]
    have hψT : HeatTest ψ := by
      refine ⟨hψs, ?_, fun p => ?_⟩
      · refine HasCompactSupport.of_support_subset_isCompact
          (K := Metric.closedBall (0 : ℝ) (T + 2) ×ˢ Metric.closedBall (0 : E4) (2 * R))
          ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) fun p hp => ?_
        have h1 : θ p.1 ≠ 0 := left_ne_zero_of_mul hp
        have h2 : u (R⁻¹ • p.2) ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hp)
        have h3 : p.1 ∈ Function.support θ := h1
        have h4 : R⁻¹ • p.2 ∈ Function.support χ := h2
        rw [θ.support_eq] at h3
        rw [χ.support_eq, mem_ball_zero_iff, hnR, div_lt_iff₀ hR0] at h4
        exact ⟨Metric.ball_subset_closedBall h3, mem_closedBall_zero_iff.2 h4.le⟩
      · exact mul_nonneg θ.nonneg (mul_nonneg χ.nonneg (H03d_Psi_nonneg hφ0 p))
    have hsubR := hsub ψ hψT fun p hp => hψ0 p (lt_of_lt_of_le hS hp)
    -- restriction to `U`
    have hψb : ∀ p : ℝ × E4, T ≤ p.1 → backOp ψ p = 0 := by
      intro p hp
      have h : p ∉ tsupport ψ := by
        rw [notMem_tsupport_iff_eventuallyEq]
        have h1 : ∀ᶠ q : ℝ × E4 in 𝓝 p, S < q.1 :=
          continuous_fst.continuousAt.eventually_const_lt (lt_of_lt_of_le hS hp)
        filter_upwards [h1] with q hq using hψ0 q hq
      exact image_eq_zero_of_notMem_tsupport fun h' => h (H03d_backOp_supp hψs h')
    have hres : ∫ p in Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set E4), f p * backOp ψ p
        = ∫ p in U, f p * backOp ψ p := by
      have h1 : ∫ p in Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set E4), f p * backOp ψ p
          = ∫ p in Set.Ico (0 : ℝ) T ×ˢ (Set.univ : Set E4), f p * backOp ψ p := by
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          (measurableSet_Ici.prod MeasurableSet.univ)
          (Set.prod_mono Set.Ico_subset_Ici_self subset_rfl) fun p hp => ?_
        have h2 : T ≤ p.1 := by
          by_contra h2
          exact hp.2 ⟨⟨hp.1.1, not_le.1 h2⟩, trivial⟩
        rw [hψb p h2, mul_zero]
      rw [h1]
      refine setIntegral_congr_set ?_
      rw [Measure.volume_eq_prod]
      exact Measure.set_prod_ae_eq Ioo_ae_eq_Ico.symm (ae_eq_refl _)
    -- the value of the operator on `U`
    set W : ℝ × E4 → ℝ := fun p => H03d_c * φ p - backOp ψ p with hW
    have hWc : Continuous W :=
      (continuous_const.mul hφ.continuous).sub (H03d_backOp_cont hψs)
    have hψw : ∀ p ∈ U, backOp ψ p = backOp w p := by
      intro p hp
      have h1 : ψ =ᶠ[𝓝 p] w := by
        have h2 : ∀ᶠ q : ℝ × E4 in 𝓝 p, q.1 ∈ Metric.ball (0 : ℝ) (T + 1) := by
          refine continuous_fst.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds ?_)
          rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hp.1.1]
          linarith [hp.1.2]
        filter_upwards [h2] with q hq
        show θ q.1 * w q = w q
        rw [θ.one_of_mem_closedBall (Metric.ball_subset_closedBall hq), one_mul]
      have hD1 : ∀ v, H03d_D v ψ =ᶠ[𝓝 p] H03d_D v w := by
        intro v
        filter_upwards [h1.fderiv (𝕜 := ℝ)] with q hq
        unfold H03d_D
        rw [hq]
      have hD2 : ∀ v, H03d_D v (H03d_D v ψ) p = H03d_D v (H03d_D v w) p := by
        intro v
        show fderiv ℝ (H03d_D v ψ) p v = fderiv ℝ (H03d_D v w) p v
        rw [(hD1 v).fderiv_eq]
      rw [H03d_backOp hψs, H03d_backOp hws, (hD1 (1, 0)).eq_of_nhds]
      simp only [hD2]
    have hWU : ∀ p ∈ U, W p =
        (∑ i : Fin 4, (2 * (R⁻¹ * du i (R⁻¹ • p.2)) * H03d_D (H03d_e i) Φ p
          + Φ p * (R⁻¹ * (R⁻¹ * ddu i (R⁻¹ • p.2))))) / 8 := by
      intro p hp
      have h1 : backOp Φ p = H03d_c * φ p := by
        rw [hΦ, H03d_backOp_Psi hφ hc, H03d_heat hφ hc]
      have h2 : u (R⁻¹ • p.2) * (H03d_c * φ p) = H03d_c * φ p := by
        by_cases h0 : φ p = 0
        · rw [h0, mul_zero, mul_zero]
        have h3 : ‖p.2‖ ≤ ρ := mem_closedBall_zero_iff.1 (hsupp p h0).2
        have h4 : u (R⁻¹ • p.2) = 1 := by
          refine χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
          rw [hnR, div_le_iff₀ hR0]
          show ‖p.2‖ ≤ 1 * R
          linarith
        rw [h4, one_mul]
      show H03d_c * φ p - backOp ψ p = _
      rw [hψw p hp, H03d_backOp_cut hus hΦs, h1, h2]
      simp only [hdu, hddu]
      ring
    -- where the derivatives of the cut-off do not vanish
    have hdz : ∀ i, ∀ x : E4, ‖x‖ < 1 ∨ 2 < ‖x‖ → du i x = 0 ∧ ddu i x = 0 := by
      intro i x hx
      have h1 : u =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) ∨ u =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        rcases hx with hx | hx
        · left
          have h2 : Metric.ball (0 : E4) 1 ∈ 𝓝 x :=
            Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)
          filter_upwards [h2] with y hy
          exact χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
        · right
          have h2 : ∀ᶠ y : E4 in 𝓝 x, 2 < ‖y‖ :=
            continuous_norm.continuousAt.eventually_const_lt hx
          filter_upwards [h2] with y hy
          refine χ.zero_of_le_dist ?_
          rw [dist_zero_right]
          exact hy.le
      have h3 : du i =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        rcases h1 with h1 | h1 <;>
        · filter_upwards [h1.fderiv (𝕜 := ℝ)] with y hy
          simp [hdu, hy]
      refine ⟨h3.eq_of_nhds, ?_⟩
      simp [hddu, h3.fderiv_eq (𝕜 := ℝ)]
    have hW0 : ∀ p ∈ U, ‖p.2‖ < R ∨ 2 * R < ‖p.2‖ → W p = 0 := by
      intro p hp h
      have h1 : ‖R⁻¹ • p.2‖ < 1 ∨ 2 < ‖R⁻¹ • p.2‖ := by
        rcases h with h | h
        · left
          rw [hnR, div_lt_one hR0]
          exact h
        · right
          rw [hnR, lt_div_iff₀ hR0]
          exact h
      rw [hWU p hp]
      have h2 := fun i => hdz i _ h1
      simp [h2]
    have hWb : ∀ p ∈ U, |W p| ≤ K0 * Real.exp (-(R ^ 2 / (4 * T))) := by
      intro p hp
      by_cases h : ‖p.2‖ < R
      · rw [hW0 p hp (Or.inl h), abs_zero]
        exact mul_nonneg hK00 (Real.exp_nonneg _)
      have h1 : R ≤ ‖p.2‖ := not_lt.1 h
      have h2 : 2 * ρ ≤ ‖p.2‖ := hRρ.trans h1
      set E := Real.exp (-(R ^ 2 / (4 * T))) with hE
      have hEp : Real.exp (-(‖p.2‖ ^ 2 / (4 * T))) ≤ E := by
        refine Real.exp_le_exp.mpr (neg_le_neg ?_)
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hR0.le h1 2) (by positivity)
      have htail : ∀ g : ℝ × E4 → ℝ, Continuous g → HasCompactSupport g →
          tsupport g ⊆ tsupport φ → |H03d_Psi g p| ≤ 2 / ρ ^ 4 * E * ∫ q, |g q| := by
        intro g hg hgc hgt
        refine (H03d_Psi_tail hg hgc hS.le hT hρ (hgs g hgt) hp.1.1.le h2).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => abs_nonneg _)
        exact mul_le_mul_of_nonneg_left hEp (by positivity)
      have hT0 : |Φ p| ≤ 2 / ρ ^ 4 * E * A0 := htail φ hφ.continuous hc subset_rfl
      have hT1 : ∀ i, |H03d_D (H03d_e i) Φ p| ≤ 2 / ρ ^ 4 * E * A1 i := by
        intro i
        rw [hΦ, H03d_D_Psi hφ hc]
        exact htail _ (H03d_D_smooth hφ _).continuous (H03d_D_compact hc _) (H03d_D_supp _)
      have hterm : ∀ i : Fin 4, |2 * (R⁻¹ * du i (R⁻¹ • p.2)) * H03d_D (H03d_e i) Φ p
            + Φ p * (R⁻¹ * (R⁻¹ * ddu i (R⁻¹ • p.2)))|
          ≤ (2 * B1 i * A1 i + A0 * B2 i) * (2 / ρ ^ 4 * E) := by
        intro i
        have h3 : |R⁻¹ * du i (R⁻¹ • p.2)| ≤ B1 i := by
          rw [abs_mul, abs_of_nonneg hRi0]
          exact (mul_le_mul hRi (hB1 i _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        have h4 : |R⁻¹ * (R⁻¹ * ddu i (R⁻¹ • p.2))| ≤ B2 i := by
          rw [abs_mul, abs_mul, abs_of_nonneg hRi0]
          have h5 : R⁻¹ * |ddu i (R⁻¹ • p.2)| ≤ B2 i :=
            (mul_le_mul hRi (hB2 i _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
          exact (mul_le_mul hRi h5 (mul_nonneg hRi0 (abs_nonneg _)) zero_le_one).trans_eq
            (one_mul _)
        refine (abs_add_le _ _).trans ?_
        have h6 : |2 * (R⁻¹ * du i (R⁻¹ • p.2)) * H03d_D (H03d_e i) Φ p|
            ≤ 2 * B1 i * (2 / ρ ^ 4 * E * A1 i) := by
          rw [abs_mul, abs_mul, abs_two]
          exact mul_le_mul (mul_le_mul_of_nonneg_left h3 two_pos.le) (hT1 i) (abs_nonneg _)
            (mul_nonneg two_pos.le (hB1' i))
        have h7 : |Φ p * (R⁻¹ * (R⁻¹ * ddu i (R⁻¹ • p.2)))| ≤ (2 / ρ ^ 4 * E * A0) * B2 i := by
          rw [abs_mul]
          exact mul_le_mul hT0 h4 (abs_nonneg _) ((abs_nonneg _).trans hT0)
        refine (add_le_add h6 h7).trans_eq ?_
        ring
      rw [hWU p hp, abs_div, show |(8 : ℝ)| = 8 by norm_num, hK0, div_mul_eq_mul_div,
        mul_assoc, Finset.sum_mul]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hterm i)
    -- the two integrals
    have hbig : 1 ≤ 2 * R := by linarith
    set V : Set (ℝ × E4) := Set.Ioo 0 T ×ˢ Metric.closedBall (0 : E4) (2 * R) with hV
    have hVU : V ⊆ U := Set.prod_mono subset_rfl (Set.subset_univ _)
    have hVm : MeasurableSet V := measurableSet_Ioo.prod Metric.isClosed_closedBall.measurableSet
    have hfWz : ∀ p ∈ U \ V, f p * W p = 0 := by
      intro p hp
      have h : 2 * R < ‖p.2‖ := by
        by_contra h
        exact hp.2 ⟨hp.1.1, mem_closedBall_zero_iff.2 (not_lt.1 h)⟩
      rw [hW0 p hp.1 (Or.inr h), mul_zero]
    have hfWV : IntegrableOn (fun p => f p * W p) V :=
      (hfi _ hbig).1.mul_bdd (c := K0 * Real.exp (-(R ^ 2 / (4 * T)))) hWc.aestronglyMeasurable
        ((ae_restrict_iff' hVm).2 (Eventually.of_forall fun p hp => hWb p (hVU hp)))
    have hfW : IntegrableOn (fun p => f p * W p) U := hfWV.of_forall_sdiff_eq_zero hUm hfWz
    have hsplit : ∫ p in U, f p * backOp ψ p
        = H03d_c * (∫ p in U, f p * φ p) - ∫ p in U, f p * W p := by
      have h1 : ∀ p, f p * backOp ψ p = H03d_c * (f p * φ p) - f p * W p := by
        intro p
        simp only [hW]
        ring
      rw [integral_congr_ae (Eventually.of_forall h1), integral_sub (hfφ.const_mul _) hfW,
        integral_const_mul]
    have hbound : ∫ p in U, f p * W p
        ≤ K0 * Real.exp (-(R ^ 2 / (4 * T))) * (C * (2 * R) ^ k) := by
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hUm hVU hfWz]
      have h1 : ∫ p in V, f p * W p
          ≤ ∫ p in V, K0 * Real.exp (-(R ^ 2 / (4 * T))) * f p := by
        refine setIntegral_mono_on hfWV ((hfi _ hbig).1.const_mul _) hVm fun p hp => ?_
        rw [mul_comm (K0 * _)]
        exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hWb p (hVU hp))) (hf0 p)
      rw [integral_const_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hfi _ hbig).2
        (mul_nonneg hK00 (Real.exp_nonneg _)))
    rw [hres, hsplit] at hsubR
    linarith
  -- the limit `R → ∞`
  have hlim : Tendsto (fun R : ℝ => K0 * C * 2 ^ k * (R ^ k * Real.exp (-R))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul (K0 * C * 2 ^ k)
  have hle : H03d_c * ∫ p in U, f p * φ p ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (max (max 1 (2 * ρ)) (4 * T))] with R hR
    have hR1 : max 1 (2 * ρ) ≤ R := le_trans (le_max_left _ _) hR
    have hR4 : 4 * T ≤ R := le_trans (le_max_right _ _) hR
    have hR0 : 0 ≤ R := le_trans zero_le_one (le_trans (le_max_left _ _) hR1)
    refine (hkey R hR1).trans ?_
    have h1 : Real.exp (-(R ^ 2 / (4 * T))) ≤ Real.exp (-R) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      rw [le_div_iff₀ (by positivity), sq]
      exact mul_le_mul_of_nonneg_left hR4 hR0
    have h2 : 0 ≤ K0 * (C * (2 * R) ^ k) :=
      mul_nonneg hK00 (mul_nonneg hC (pow_nonneg (mul_nonneg two_pos.le hR0) _))
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    rw [mul_pow] at h3 ⊢
    nlinarith [h3]
  have hnn : ∀ p, 0 ≤ f p * φ p := fun p => mul_nonneg (hf0 p) (hφ0 p)
  have hzero : ∫ p in U, f p * φ p = 0 := by
    refine le_antisymm ?_ (integral_nonneg hnn)
    by_contra h
    exact absurd hle (not_le.2 (mul_pos H03d_c_pos (not_le.1 h)))
  exact (integral_eq_zero_iff_of_nonneg hnn hfφ).1 hzero

theorem H03d_proof : H03d_duality := by
  intro T hT f hf hf0 hmass hsub
  obtain ⟨C, k, hmass⟩ := hmass
  have hmass' : ∀ R : ℝ, 1 ≤ R →
      ∫⁻ p in Set.Ioo 0 T ×ˢ Metric.closedBall (0 : E4) R, ENNReal.ofReal (f p) ≤
        ENNReal.ofReal (max C 0 * R ^ k) := fun R hR =>
    (hmass R hR).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (zero_le_one.trans hR) _)))
  have hn3 : ∀ n : ℕ, (0 : ℝ) < n + 3 := fun n => by positivity
  have hrIn : ∀ n : ℕ, 0 < T / 2 - T / (n + 3) := by
    intro n
    have h : T / (n + 3) < T / 2 := by
      refine div_lt_div_of_pos_left hT two_pos ?_
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    linarith
  have hrOut : ∀ n : ℕ, T / 2 - T / (n + 3) < T / 2 - T / (2 * (n + 3)) := by
    intro n
    have h : T / (2 * ((n : ℝ) + 3)) < T / (n + 3) :=
      div_lt_div_of_pos_left hT (hn3 n) (by linarith [hn3 n])
    linarith
  let α : ℕ → ContDiffBump (T / 2 : ℝ) := fun n => ⟨_, _, hrIn n, hrOut n⟩
  let β : ℕ → ContDiffBump (0 : E4) := fun n => ⟨n + 1, n + 2, by positivity, by linarith⟩
  have h : ∀ n, ∀ᵐ p ∂volume.restrict (Set.Ioo 0 T ×ˢ (Set.univ : Set E4)),
      f p * (α n p.1 * β n p.2) = 0 := by
    intro n
    have ha : 0 < T / (2 * ((n : ℝ) + 3)) := div_pos hT (by positivity)
    refine H03d_zero hT hf hf0 (le_max_right C 0) hmass' hsub
      (φ := fun p => α n p.1 * β n p.2)
      (((α n).contDiff.comp contDiff_fst).mul ((β n).contDiff.comp contDiff_snd))
      (fun p => mul_nonneg (α n).nonneg (β n).nonneg) (a := T / (2 * (n + 3)))
      (S := T - T / (2 * (n + 3))) (ρ := n + 2) ha (by linarith) (by positivity)
      fun p hp => ?_
    have h1 : p.1 ∈ Function.support (α n) := left_ne_zero_of_mul hp
    have h2 : p.2 ∈ Function.support (β n) := right_ne_zero_of_mul hp
    rw [(α n).support_eq, Real.ball_eq_Ioo] at h1
    rw [(β n).support_eq] at h2
    have h3 : T / 2 - (α n).rOut = T / (2 * (n + 3)) := by
      show T / 2 - (T / 2 - T / (2 * (n + 3))) = T / (2 * (n + 3))
      ring
    have h4 : T / 2 + (α n).rOut = T - T / (2 * (n + 3)) := by
      show T / 2 + (T / 2 - T / (2 * (n + 3))) = T - T / (2 * (n + 3))
      ring
    rw [h3, h4] at h1
    exact ⟨⟨h1.1.le, h1.2.le⟩, Metric.ball_subset_closedBall h2⟩
  rw [← ae_all_iff] at h
  have hUm : MeasurableSet (Set.Ioo 0 T ×ˢ (Set.univ : Set E4)) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  filter_upwards [h, ae_restrict_mem hUm] with p hp hpU
  have hp1 : 0 < p.1 := hpU.1.1
  have hp2 : 0 < T - p.1 := sub_pos.2 hpU.1.2
  obtain ⟨n, hn⟩ := exists_nat_gt (max (T / p.1) (max (T / (T - p.1)) ‖p.2‖))
  have h1 : T / p.1 < n := lt_of_le_of_lt (le_max_left _ _) hn
  have h2 : T / (T - p.1) < n :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have h3 : ‖p.2‖ < n := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have h4 : T / (n + 3) ≤ p.1 := by
    rw [div_le_iff₀ (hn3 n)]
    rw [div_lt_iff₀ hp1] at h1
    nlinarith
  have h5 : T / (n + 3) ≤ T - p.1 := by
    rw [div_le_iff₀ (hn3 n)]
    rw [div_lt_iff₀ hp2] at h2
    nlinarith
  have h6 : α n p.1 = 1 := by
    refine (α n).one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    show -(T / 2 - T / (n + 3)) ≤ p.1 - T / 2 ∧ p.1 - T / 2 ≤ T / 2 - T / (n + 3)
    constructor <;> linarith
  have h7 : β n p.2 = 1 := by
    refine (β n).one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
    show ‖p.2‖ ≤ n + 1
    linarith
  have h8 := hp n
  rw [h6, h7, mul_one, mul_one] at h8
  exact h8

end D4
