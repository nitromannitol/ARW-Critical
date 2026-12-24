/- The pinned field tested on `φ_ε^x`, `0 < ε ≤ 1`, is bounded in `L²`. -/
import D4.Stage3.Pieces
import D4.Proofs.All

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- `E F(y)²` grows at most quadratically in `y`. -/
private lemma SH2c_pinnedBound_var {χ : 𝓢(ℝ, ℝ)} {C : ℝ} (h0 : kappa χ 0 = 1)
    (hC : ∀ x : E4, 0 ≤ 1 - kappa χ x ∧ 1 - kappa χ x ≤ C * ‖x‖ ^ 2) (y : E4) :
    pinnedCov χ y y ≤ C * ‖y‖ ^ 2 := by
  have hC0 : 0 ≤ C * ‖y‖ ^ 2 := (hC y).1.trans (hC y).2
  have hg : IntegrableOn (fun t : ℝ => 2 * (C * ‖y‖ ^ 2) * t ^ (-3 : ℝ)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul _
  have h := norm_integral_le_of_norm_le (μ := volume.restrict (Set.Ioi (1 : ℝ)))
    (f := fun t : ℝ => (kappa χ (t⁻¹ • (y - y)) - kappa χ (t⁻¹ • y) - kappa χ (t⁻¹ • y) + 1) / t)
    hg ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 1 < t) => by
      have ht0 : 0 < t := one_pos.trans ht
      have e : kappa χ (t⁻¹ • (y - y)) - kappa χ (t⁻¹ • y) - kappa χ (t⁻¹ • y) + 1 =
          2 * (1 - kappa χ (t⁻¹ • y)) := by
        rw [sub_self, smul_zero, h0]
        ring
      have h1 := hC (t⁻¹ • y)
      rw [norm_smul, norm_inv, Real.norm_of_nonneg ht0.le] at h1
      have e3 : t ^ (-3 : ℝ) = (t ^ 3)⁻¹ := by
        rw [Real.rpow_neg ht0.le]
        norm_num
      rw [e, Real.norm_of_nonneg (div_nonneg (mul_nonneg zero_le_two h1.1) ht0.le), e3,
        div_le_iff₀ ht0]
      refine (mul_le_mul_of_nonneg_left h1.2 zero_le_two).trans (le_of_eq ?_)
      field_simp))
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) one_pos] at h
  refine (Real.le_norm_self _).trans (h.trans (le_of_eq ?_))
  rw [Real.one_rpow]
  ring

/-- Cauchy-Schwarz with the weight `|ψ|`. -/
private lemma SH2c_pinnedBound_cs {f ψ : E4 → ℝ} (hf : Continuous f) (hψ : Continuous ψ)
    (hs : HasCompactSupport ψ) :
    (∫ z, f z * ψ z) ^ 2 ≤ (∫ z, |ψ z|) * ∫ z, f z ^ 2 * |ψ z| := by
  have hsa : HasCompactSupport fun z => |ψ z| := hs.comp_left abs_zero
  have hA : Integrable fun z => |ψ z| := (hψ.abs).integrable_of_hasCompactSupport hsa
  have hB : Integrable fun z => |f z| * |ψ z| :=
    (hf.abs.mul hψ.abs).integrable_of_hasCompactSupport hsa.mul_left
  have hQ : Integrable fun z => f z ^ 2 * |ψ z| :=
    ((hf.pow 2).mul hψ.abs).integrable_of_hasCompactSupport hsa.mul_left
  have hd := discrim_le_zero (a := ∫ z, |ψ z|) (b := -2 * ∫ z, |f z| * |ψ z|)
    (c := ∫ z, f z ^ 2 * |ψ z|) fun t => by
    have e : (∫ z, (t - |f z|) ^ 2 * |ψ z|) =
        (∫ z, |ψ z|) * (t * t) + (-2 * ∫ z, |f z| * |ψ z|) * t + ∫ z, f z ^ 2 * |ψ z| := by
      have ept : ∀ z, (t - |f z|) ^ 2 * |ψ z| =
          t * t * |ψ z| + -2 * t * (|f z| * |ψ z|) + f z ^ 2 * |ψ z| := fun z => by
        rw [← sq_abs (f z)]
        ring
      have h12 : Integrable fun z => t * t * |ψ z| + -2 * t * (|f z| * |ψ z|) :=
        (hA.const_mul _).add (hB.const_mul _)
      simp only [ept]
      rw [integral_add h12 hQ, integral_add (hA.const_mul _) (hB.const_mul _),
        integral_const_mul, integral_const_mul]
      ring
    rw [← e]
    exact integral_nonneg fun z => mul_nonneg (sq_nonneg _) (abs_nonneg _)
  rw [discrim] at hd
  have h1 : |∫ z, f z * ψ z| ≤ ∫ z, |f z| * |ψ z| := by
    refine abs_integral_le_integral_abs.trans (le_of_eq ?_)
    simp only [abs_mul]
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at h2
  nlinarith [h2, hd]

theorem SH2c_pinnedBound_holds : SH2c_pinnedBound := by
  intro χ hχ φ hφ x
  obtain ⟨-, h0, C, hC⟩ := S07_kappa_proved χ hχ
  obtain ⟨M, hM⟩ := (IsCompact.isBounded hφ.2.1).exists_norm_le
  set R : ℝ := ‖x‖ + |M| with hRdef
  refine ⟨(∫ w, |φ w|) * (|C| * R ^ 2 * ∫ w, |φ w|), fun Ω _ P _ F hF ε hε hε1 => ?_⟩
  set ψ := shrink ε x φ with hψdef
  have hψt := isTestFn_shrink hφ hε x
  rw [← hψdef] at hψt
  have hψc : Continuous ψ := hψt.1.continuous
  have hψs : HasCompactSupport ψ := hψt.2.1
  have hψi : Integrable ψ := hψc.integrable_of_hasCompactSupport hψs
  have hA : ∫ z, |ψ z| = ∫ w, |φ w| := integral_abs_shrink φ hε x
  have hsupp : ∀ z, ψ z ≠ 0 → ‖z‖ ≤ R := by
    intro z hz
    have hw : ‖ε⁻¹ • (z - x)‖ ≤ M :=
      hM _ (subset_tsupport φ (right_ne_zero_of_mul hz))
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_le_iff₀ hε] at hw
    have hzx : ‖z - x‖ ≤ |M| := by
      refine hw.trans ((mul_le_mul_of_nonneg_left (le_abs_self M) hε.le).trans ?_)
      exact mul_le_of_le_one_left (abs_nonneg M) hε1
    linarith [norm_le_norm_add_norm_sub' z x]
  have hFm : Measurable fun p : Ω × E4 => F p.2 p.1 :=
    (measurable_uncurry_of_continuous_of_measurable hF.continuous hF.measurable).comp
      measurable_swap
  have hψm : Measurable fun p : Ω × E4 => ψ p.2 := hψc.measurable.comp measurable_snd
  set H : Ω × E4 → ℝ := fun p => F p.2 p.1 ^ 2 * |ψ p.2| with hHdef
  have hHm : Measurable H := (hFm.pow_const 2).mul (continuous_abs.measurable.comp hψm)
  have h2 : ∀ z, Integrable (fun ω => F z ω ^ 2) P := fun z =>
    (hF.gaussian.hasGaussianLaw_eval z).memLp_two.integrable_sq
  have hsec : ∀ z, ∫ ω, H (ω, z) ∂P ≤ |C| * R ^ 2 * |ψ z| := by
    intro z
    simp only [hHdef]
    rw [integral_mul_const]
    by_cases hz : ψ z = 0
    · simp [hz]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have e : (∫ ω, F z ω ^ 2 ∂P) = pinnedCov χ z z := by
      simp only [sq]
      exact hF.covariance z z
    rw [e]
    refine (SH2c_pinnedBound_var h0 hC z).trans ?_
    exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) (hsupp z hz) 2)
      (sq_nonneg _) (abs_nonneg _)
  have hHnn : ∀ p, 0 ≤ H p := fun p => mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have hHnorm : ∀ z, ∫ ω, ‖H (ω, z)‖ ∂P = ∫ ω, H (ω, z) ∂P := fun z => by
    simp only [Real.norm_of_nonneg (hHnn _)]
  have hbound : Integrable fun z => |C| * R ^ 2 * |ψ z| := hψi.abs.const_mul _
  have houter : Integrable fun z => ∫ ω, H (ω, z) ∂P := by
    refine hbound.mono' hHm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun ω => hHnn _)]
    exact hsec z
  have hH : Integrable H (P.prod volume) := by
    refine (integrable_prod_iff' hHm.aestronglyMeasurable).2
      ⟨ae_of_all _ fun z => (h2 z).mul_const |ψ z|, ?_⟩
    simp only [hHnorm]
    exact houter
  have hQ : Integrable (fun ω : Ω => ∫ z : E4, H (ω, z)) P := hH.integral_prod_left
  have hIm : StronglyMeasurable fun ω => ∫ z, F z ω * ψ z :=
    (hFm.mul hψm).stronglyMeasurable.integral_prod_right'
  have hpt : ∀ ω, (∫ z, F z ω * ψ z) ^ 2 ≤ (∫ w, |φ w|) * ∫ z : E4, H (ω, z) := fun ω => by
    rw [← hA]
    exact SH2c_pinnedBound_cs (hF.continuous ω) hψc hψs
  have hI2 : Integrable (fun ω => (∫ z, F z ω * ψ z) ^ 2) P := by
    refine (hQ.const_mul (∫ w, |φ w|)).mono'
      (hIm.pow 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt ω
  refine ⟨(memLp_two_iff_integrable_sq hIm.aestronglyMeasurable).2 hI2, ?_⟩
  have hA0 : (0 : ℝ) ≤ ∫ w, |φ w| := integral_nonneg fun w => abs_nonneg _
  calc ∫ ω, (∫ z, F z ω * ψ z) ^ 2 ∂P
      ≤ ∫ ω, (∫ w, |φ w|) * (∫ z, H (ω, z)) ∂P := integral_mono hI2 (hQ.const_mul (∫ w, |φ w|)) hpt
    _ = (∫ w, |φ w|) * ∫ z, ∫ ω, H (ω, z) ∂P := by
        rw [integral_const_mul]
        congr 1
        exact integral_integral_swap (f := fun ω z => H (ω, z)) hH
    _ ≤ (∫ w, |φ w|) * ∫ z, |C| * R ^ 2 * |ψ z| :=
        mul_le_mul_of_nonneg_left (integral_mono houter hbound hsec) hA0
    _ = (∫ w, |φ w|) * (|C| * R ^ 2 * ∫ w, |φ w|) := by
        rw [integral_const_mul, hA]

end D4
