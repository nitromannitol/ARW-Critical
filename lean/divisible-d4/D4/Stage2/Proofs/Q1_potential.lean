/-
A test function of integral zero on `ℝ⁴` has a square integrable potential, with square norm the
membrane variance (`Q1_potential`): divide the transform by `|ξ|²` and transform back.
-/
import D4.Stage2.Proofs.Q1_unique

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped NNReal Topology SchwartzMap FourierTransform ContDiff Laplacian InnerProductSpace

namespace D4

/-- The square of the `L²` norm is the integral of the squared norm. -/
private theorem Q1_potential_normsq (f : Lp (α := E4) ℂ 2) :
    ∫ x, ‖(f : E4 → ℂ) x‖ ^ 2 = ‖f‖ ^ 2 := by
  have h1 : RCLike.re ⟪f, f⟫_ℂ = ‖f‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) f
  rw [← h1, MeasureTheory.L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  exact integral_congr_ae (ae_of_all _ fun x => (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm)

theorem Q1_potential_holds : Q1_potential := by
  intro φ hφ hφ0
  have hφC : HasCompactSupport (fun x => (φ x : ℂ)) := hφ.2.1.comp_left Complex.ofReal_zero
  set Φ0 : 𝓢(E4, ℂ) := hφC.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ.1) with hΦ0
  set Φ : 𝓢(E4, ℂ) := 𝓕 Φ0 with hΦ
  have hΦcoe : (Φ : E4 → ℂ) = 𝓕 (fun x => (φ x : ℂ)) := by
    rw [hΦ, SchwartzMap.fourier_coe]; rfl
  have hΦzero : Φ 0 = 0 := by
    rw [hΦcoe, Real.fourier_eq]
    simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul]
    rw [integral_complex_ofReal, hφ0, Complex.ofReal_zero]
  set K : ℝ := SchwartzMap.seminorm ℝ 0 1 Φ with hK
  have hK0 : 0 ≤ K := apply_nonneg _ _
  have hlip : ∀ ξ, ‖Φ ξ‖ ≤ K * ‖ξ‖ := by
    intro ξ
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := (Φ : E4 → ℂ))
      (s := Set.univ) (C := K) (x := 0) (y := ξ) (fun x _ => Φ.differentiableAt)
      (fun x _ => by
        rw [← norm_iteratedFDeriv_one]
        exact Φ.norm_iteratedFDeriv_le_seminorm ℝ 1 x)
      convex_univ (Set.mem_univ _) (Set.mem_univ _)
    simpa [hΦzero] using h
  set G : E4 → ℂ := fun ξ => (8 / (2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) • Φ ξ with hGdef
  have hGm : AEStronglyMeasurable G volume := by
    have h1 : Measurable fun ξ : E4 => (8 / (2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) := by fun_prop
    exact h1.aestronglyMeasurable.smul Φ.continuous.aestronglyMeasurable
  have hGsq : ∀ ξ, ‖G ξ‖ ^ 2 = 64 * (‖Φ ξ‖ ^ 2 / (2 * Real.pi * ‖ξ‖) ^ 4) := by
    intro ξ
    rw [hGdef]
    simp only
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow]
    ring
  have hG : MemLp G 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hGm]
    have hball : IntegrableOn (fun ξ : E4 => ‖ξ‖ ^ (-(2 : ℝ))) (Metric.ball 0 1) volume := by
      refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) (by simp) (by simp; norm_num)
        (ae_of_all _ fun ξ => ?_) ?_
      · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]
      · exact (by fun_prop : Measurable fun ξ : E4 => ‖ξ‖ ^ (-(2 : ℝ))).aestronglyMeasurable
    have hdom : Integrable (fun ξ : E4 => (Metric.ball (0 : E4) 1).indicator
        (fun ξ => 64 * K ^ 2 * ‖ξ‖ ^ (-(2 : ℝ))) ξ + 64 * ‖Φ ξ‖ ^ 2) volume :=
      ((integrable_indicator_iff measurableSet_ball).2 (hball.const_mul _)).add
        (((memLp_two_iff_integrable_sq_norm Φ.continuous.aestronglyMeasurable).1
          (Φ.memLp 2)).const_mul 64)
    refine hdom.mono' (hGm.norm.pow 2) (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity), hGsq]
    have h2pi : 1 ≤ 2 * Real.pi := by have := Real.pi_gt_three; linarith
    by_cases hξ : ξ ∈ Metric.ball (0 : E4) 1
    · rw [Set.indicator_of_mem hξ]
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      rcases eq_or_ne ξ 0 with h0 | h0
      · simp [h0]
      have hn : 0 < ‖ξ‖ := norm_pos_iff.2 h0
      have hr : ‖ξ‖ ^ (-(2 : ℝ)) = (‖ξ‖ ^ 2)⁻¹ := by
        rw [Real.rpow_neg hn.le]; norm_num
      have h1 : ‖Φ ξ‖ ^ 2 ≤ (K * ‖ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hlip ξ) 2
      have h3 : ‖ξ‖ ^ 4 ≤ (2 * Real.pi * ‖ξ‖) ^ 4 :=
        pow_le_pow_left₀ hn.le (le_mul_of_one_le_left hn.le h2pi) 4
      rw [hr, mul_assoc (64 : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 64)
      refine (div_le_div₀ (by positivity) h1 (by positivity) h3).trans (le_of_eq ?_)
      field_simp
    · rw [Set.indicator_of_notMem hξ, zero_add]
      refine mul_le_mul_of_nonneg_left (div_le_self (by positivity) ?_) (by norm_num)
      refine one_le_pow₀ (one_le_mul_of_one_le_of_one_le h2pi ?_)
      simpa using hξ
  set Ghat := hG.toLp G with hGhat
  have hGhae : (Ghat : E4 → ℂ) =ᵐ[volume] G := hG.coeFn_toLp
  set gC := 𝓕⁻ Ghat with hgC
  have hFg : 𝓕 gC = Ghat := FourierTransform.fourier_fourierInv_eq Ghat
  have hgm : MemLp (gC : E4 → ℂ) 2 volume := Lp.memLp gC
  -- the complex equation
  have heq : ∀ ψ : E4 → ℝ, IsTestFn Set.univ ψ →
      Integrable (fun x => (gC : E4 → ℂ) x * ((Δ ψ x : ℝ) : ℂ)) volume ∧
      ∫ x, (gC : E4 → ℂ) x * ((Δ ψ x : ℝ) : ℂ) = ((-(8 * ∫ x, φ x * ψ x) : ℝ) : ℂ) := by
    intro ψ hψ
    have hψC : HasCompactSupport (fun x => (ψ x : ℂ)) := hψ.2.1.comp_left Complex.ofReal_zero
    set H : 𝓢(E4, ℂ) := hψC.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hψ.1) with hH
    have hHcoe : (H : E4 → ℂ) = Complex.ofRealCLM ∘ ψ := rfl
    have hΔH : ∀ x, Δ H x = ((Δ ψ x : ℝ) : ℂ) := by
      intro x
      rw [SchwartzMap.laplacian_apply, hHcoe, ContDiffAt.laplacian_CLM_comp_left
        ((hψ.1.of_le ENat.LEInfty.out).contDiffAt), Function.comp_apply,
        Complex.ofRealCLM_apply]
    have hFD : ∀ ξ, 𝓕 (Δ H) ξ = -(((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ) * 𝓕 H ξ := by
      intro ξ
      have htg : (fun x : E4 => ‖x‖ ^ 2).HasTemperateGrowth := by fun_prop
      have e : 𝓕 (Δ H) = -(2 * Real.pi) ^ 2 • SchwartzMap.smulLeftCLM ℂ
          (fun x : E4 => ‖x‖ ^ 2) (𝓕 H) := by
        rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM, FourierTransform.fourier_smul,
          SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
      rw [e, smul_apply, SchwartzMap.smulLeftCLM_apply_apply htg]
      simp only [Complex.real_smul]
      push_cast
      ring
    have hleft : ⟪((Δ H).toLp 2 volume), gC⟫_ℂ
        = ∫ x, (gC : E4 → ℂ) x * ((Δ ψ x : ℝ) : ℂ) := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(Δ H).coeFn_toLp 2 volume] with x h1
      rw [h1, RCLike.inner_apply, hΔH, Complex.conj_ofReal]
    have hP : ⟪((Δ H).toLp 2 volume), gC⟫_ℂ = ⟪(𝓕 (Δ H)).toLp 2 volume, Ghat⟫_ℂ := by
      rw [← SchwartzMap.toLp_fourier_eq, ← hFg, Lp.inner_fourier_eq]
    have hright : ⟪(𝓕 (Δ H)).toLp 2 volume, Ghat⟫_ℂ
        = -8 * ⟪(𝓕 H).toLp 2 volume, Φ.toLp 2 volume⟫_ℂ := by
      rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      have h0ae : ∀ᵐ ξ : E4 ∂volume, ξ ≠ 0 := by simp [ae_iff, measure_singleton]
      filter_upwards [(𝓕 (Δ H)).coeFn_toLp 2 volume, (𝓕 H).coeFn_toLp 2 volume,
        Φ.coeFn_toLp 2 volume, hGhae, h0ae] with ξ h1 h2 h3 h4 h5
      have hn : (2 * Real.pi * ‖ξ‖) ^ 2 ≠ 0 := by
        have : 0 < ‖ξ‖ := norm_pos_iff.2 h5
        positivity
      have h6 : (((2 * Real.pi * ‖ξ‖) ^ 2 : ℝ) : ℂ) * G ξ = 8 * Φ ξ := by
        rw [hGdef]
        simp only [Complex.real_smul]
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ hn]
        norm_num
      rw [h1, h2, h3, h4, RCLike.inner_apply, RCLike.inner_apply, hFD, map_mul, map_neg,
        Complex.conj_ofReal]
      linear_combination -(starRingEnd ℂ) (𝓕 H ξ) * h6
    have hlast : ⟪(𝓕 H).toLp 2 volume, Φ.toLp 2 volume⟫_ℂ
        = ((∫ x, φ x * ψ x : ℝ) : ℂ) := by
      rw [hΦ, ← SchwartzMap.toLp_fourier_eq, ← SchwartzMap.toLp_fourier_eq, Lp.inner_fourier_eq,
        MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
      refine integral_congr_ae ?_
      filter_upwards [H.coeFn_toLp 2 volume, Φ0.coeFn_toLp 2 volume] with x h1 h2
      rw [h1, h2, RCLike.inner_apply]
      show (φ x : ℂ) * (starRingEnd ℂ) (ψ x : ℂ) = ((φ x * ψ x : ℝ) : ℂ)
      rw [Complex.conj_ofReal, Complex.ofReal_mul]
    refine ⟨?_, ?_⟩
    · refine (hgm.integrable_mul ((Δ H).memLp 2)).congr (ae_of_all _ fun x => ?_)
      simp [hΔH]
    · rw [← hleft, hP, hright, hlast]
      push_cast
      ring
  set g : E4 → ℝ := fun x => ((gC : E4 → ℂ) x).re with hgdef
  have hg : MemLp g 2 volume := hgm.re
  have hpot : IsPotential φ g := by
    intro ψ hψ
    obtain ⟨hint, hval⟩ := heq ψ hψ
    have h1 := Complex.reCLM.integral_comp_comm hint
    simp only [Complex.reCLM_apply, Complex.re_mul_ofReal] at h1
    rw [hval, Complex.ofReal_re] at h1
    exact h1
  have him : (fun x => ((gC : E4 → ℂ) x).im) =ᵐ[volume] 0 := by
    refine Q1_unique_holds _ hgm.im fun ψ hψ => ?_
    obtain ⟨hint, hval⟩ := heq ψ hψ
    have h1 := Complex.imCLM.integral_comp_comm hint
    simp only [Complex.imCLM_apply, Complex.im_mul_ofReal] at h1
    rw [hval, Complex.ofReal_im] at h1
    exact h1
  refine ⟨g, hg, hpot, ?_⟩
  have h1 : ∫ x, g x ^ 2 = ∫ x, ‖(gC : E4 → ℂ) x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [him] with x hx
    simp only [Pi.zero_apply] at hx
    rw [Complex.sq_norm, Complex.normSq_apply, hx, hgdef]
    ring
  have h2 : ∫ ξ, ‖(Ghat : E4 → ℂ) ξ‖ ^ 2 = membraneCov4 1 φ φ := by
    unfold membraneCov4
    rw [mul_one, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hGhae] with ξ h
    rw [h, hGsq, ← hΦcoe, Complex.mul_conj, ← Complex.ofReal_pow, ← Complex.ofReal_div,
      Complex.ofReal_re, Complex.sq_norm]
  rw [h1, Q1_potential_normsq, ← h2, Q1_potential_normsq, ← hFg, Lp.norm_fourier_eq]

end D4

#print axioms D4.Q1_potential_holds
