-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
An allowed function `χ` exists (l.93-96): the square of the Fourier transform of a
real, even, nonzero smooth bump.
-/
import D4.Pieces.Scales

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap FourierTransform Convolution

namespace D4

theorem S01_admissible_holds : S01_admissible := by
  let bmp : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let φ : ℝ → ℂ := fun x => ((bmp x : ℝ) : ℂ)
  have hφc : HasCompactSupport φ := bmp.hasCompactSupport.comp_left Complex.ofReal_zero
  have hφs : ContDiff ℝ (⊤ : ℕ∞) φ := Complex.ofRealCLM.contDiff.comp bmp.contDiff
  have hφcont : Continuous φ := hφs.continuous
  have hφi : Integrable φ := hφcont.integrable_of_hasCompactSupport hφc
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : 𝓢(ℝ, ℂ), ⇑Φ = φ := ⟨hφc.toSchwartzMap hφs, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : 𝓢(ℝ, ℂ), G = 𝓕 Φ := ⟨_, rfl⟩
  have hGφ : ∀ t : ℝ, G t = ∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * t) * Complex.I) * φ v := by
    intro t
    rw [hG, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul, hΦ]
    simp only [smul_eq_mul]
  have hGneg : ∀ t : ℝ, G (-t) = G t := by
    intro t
    rw [hGφ, hGφ, ← integral_neg_eq_self]
    congr 1
    funext v
    have h1 : φ (-v) = φ v := by simp only [φ, bmp.neg]
    have h2 : -2 * Real.pi * -v * -t = -2 * Real.pi * v * t := by ring
    rw [h1, h2]
  have hGconj : ∀ t : ℝ, (starRingEnd ℂ) (G t) = G t := by
    intro t
    conv_rhs => rw [← hGneg t]
    rw [hGφ, hGφ, ← integral_conj]
    congr 1
    funext v
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have h1 : (starRingEnd ℂ) (φ v) = φ v := by simp only [φ, Complex.conj_ofReal]
    rw [h1]
    congr 2
    push_cast
    ring
  have hGre : ∀ t : ℝ, ((G t).re : ℂ) = G t := fun t => Complex.conj_eq_iff_re.1 (hGconj t)
  -- the square of the real part
  obtain ⟨Gr, hGr⟩ : ∃ Gr : 𝓢(ℝ, ℝ), ∀ t, Gr t = (G t).re :=
    ⟨SchwartzMap.postcompCLM Complex.reCLM G, fun t => rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : 𝓢(ℝ, ℝ), ∀ t, χ t = Gr t * Gr t :=
    ⟨SchwartzMap.smulLeftCLM ℝ (⇑Gr) Gr, fun t => by
      rw [SchwartzMap.smulLeftCLM_apply_apply Gr.hasTemperateGrowth, smul_eq_mul]⟩
  have hG0 : (G 0).re = ∫ v : ℝ, bmp v := by
    have h1 : G 0 = ((∫ v : ℝ, bmp v : ℝ) : ℂ) := by
      rw [hGφ, ← integral_complex_ofReal]
      congr 1
      funext v
      simp [φ]
    rw [h1, Complex.ofReal_re]
  refine ⟨χ, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro h0
    have h1 : χ 0 = 0 := by rw [h0]; rfl
    rw [hχ, hGr, hG0] at h1
    have h2 : 0 < ∫ v : ℝ, bmp v := bmp.integral_pos
    exact (mul_pos h2 h2).ne' h1
  · intro t
    rw [hχ, hχ, hGr, hGr, hGneg]
  · intro t
    rw [hχ]
    exact mul_self_nonneg _
  · -- the Fourier transform of `χ` is the reflected self-convolution of the bump
    obtain ⟨H, hH⟩ : ∃ H : ℝ → ℂ, H = φ ⋆[ContinuousLinearMap.mul ℂ ℂ] φ := ⟨_, rfl⟩
    have hHc : HasCompactSupport H := by
      rw [hH]; exact HasCompactSupport.convolution _ hφc hφc
    have hHs : ContDiff ℝ (⊤ : ℕ∞) H := by
      have hHR : H = φ ⋆[ContinuousLinearMap.mul ℝ ℂ] φ := by
        rw [hH]
        rfl
      rw [hHR]
      exact hφc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) hφi.locallyIntegrable hφs
    obtain ⟨Hs, hHs'⟩ : ∃ Hs : 𝓢(ℝ, ℂ), ⇑Hs = H := ⟨hHc.toSchwartzMap hHs, rfl⟩
    have hFH : (fun t : ℝ => (χ t : ℂ)) = ⇑(𝓕 Hs : 𝓢(ℝ, ℂ)) := by
      funext t
      rw [SchwartzMap.fourier_coe, hHs', hH, Real.fourier_mul_convolution_eq hφi hφi,
        ← hΦ, ← SchwartzMap.fourier_coe, ← hG, hχ, hGr, Complex.ofReal_mul, hGre]
    have h2 : 𝓕 (fun t : ℝ => (χ t : ℂ)) = fun w => H (-w) := by
      funext w
      rw [hFH, ← SchwartzMap.fourier_coe]
      have h3 : 𝓕⁻ (𝓕 Hs) = Hs := FourierTransform.fourierInv_fourier_eq Hs
      have h4 := congrArg (fun f : 𝓢(ℝ, ℂ) => f (-w)) h3
      simp only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg, hHs'] at h4
      rw [SchwartzMap.fourier_coe]
      exact h4
    rw [h2]
    exact hHc.comp_homeomorph (Homeomorph.neg ℝ)

end D4
