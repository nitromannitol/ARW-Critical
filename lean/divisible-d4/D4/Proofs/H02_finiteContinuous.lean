/-
At a point of finite potentials a solution with a polynomially bounded source is finite at
every time and continuous in time.
-/
import D4.Proofs.Shared.HeatPot

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology

namespace D4

/-- Finiteness and continuity of a solution at a point of finite potentials. -/
theorem H02_finiteContinuous_holds : H02_finiteContinuous := by
  intro μ hμ g hg v hv x hx
  have _ : IsLocallyFiniteMeasure μ := hμ.1
  obtain ⟨C0, k, hC0⟩ := hg.growth
  set C := max C0 0 with hCdef
  have hC : 0 ≤ C := le_max_right _ _
  set s : ℝ → E4 → ℝ := fun r y => (srcVal g y (v r y)).toReal with hs
  have htop : ∀ r y, srcVal g y (v r y) ≠ ∞ := fun r y => by
    unfold srcVal
    split
    · exact ENNReal.zero_ne_top
    · exact ENNReal.ofReal_ne_top
  have hsv : ∀ r y, ENNReal.ofReal (s r y) = srcVal g y (v r y) := fun r y =>
    ENNReal.ofReal_toReal (htop r y)
  have hsm : Measurable (Function.uncurry s) := by
    refine Measurable.ennreal_toReal ?_
    have hv' : Measurable fun p : ℝ × E4 => v p.1 p.2 := hv.1
    have hg' : Measurable fun p : ℝ × E4 => g p.2 (v p.1 p.2).toReal :=
      hg.measurable.comp (measurable_snd.prodMk hv'.ennreal_toReal)
    exact Measurable.ite (hv' (measurableSet_singleton ∞)) measurable_const hg'.ennreal_ofReal
  have hsb : ∀ r y, s r y ≤ C * (1 + ‖y‖) ^ k := fun r y => by
    by_cases h : v r y = ∞
    · simp only [hs, srcVal, ite_eq_left h, ENNReal.toReal_zero]
      exact mul_nonneg hC (by positivity)
    · simp only [hs, srcVal, ite_eq_right h]
      rw [ENNReal.toReal_ofReal (hg.nonneg _ _ ENNReal.toReal_nonneg)]
      exact (hC0 _ _ ENNReal.toReal_nonneg).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hsabs : ∀ r y, |s r y| ≤ C * (1 + ‖y‖) ^ k := fun r y => by
    rw [abs_of_nonneg (show 0 ≤ s r y from ENNReal.toReal_nonneg)]
    exact hsb r y
  have hfinite : ∀ t, v t x ≠ ∞ := by
    intro t
    rw [hv.2 t x]
    rcases le_or_gt t 0 with ht | ht
    · rw [Set.Ioo_eq_empty (not_lt.2 ht)]
      simp
    refine (HeatPot_finite hx ht hC (fun r y => srcVal g y (v r y)) (k := k) fun r y => ?_).ne
    rw [← hsv]
    exact ENNReal.ofReal_le_ofReal (hsb r y)
  have heq : ∀ t, (v t x).toReal
      = ∫ r in Set.Ioo 0 t, ∫ y, heatKernelBM 4 (t - r) x y * s r y ∂μ := by
    intro t
    have hm : Measurable fun p : ℝ × E4 => heatKernelBM 4 (t - p.1) x p.2 * s p.1 p.2 :=
      ((HeatPot_kernel_measurable x).comp
        ((measurable_const.sub measurable_fst).prodMk measurable_snd)).mul hsm
    have h0 : ∀ r ∈ Set.Ioo 0 t, ∀ y, 0 ≤ heatKernelBM 4 (t - r) x y * s r y := fun r hr y =>
      mul_nonneg (HeatPot_kernel_nonneg (by linarith [hr.2]) x y) ENNReal.toReal_nonneg
    have hl : v t x = ∫⁻ r in Set.Ioo 0 t, ∫⁻ y,
        ENNReal.ofReal (heatKernelBM 4 (t - r) x y * s r y) ∂μ := by
      rw [hv.2 t x]
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      refine lintegral_congr fun y => ?_
      rw [← hsv, ← ENNReal.ofReal_mul (HeatPot_kernel_nonneg (by linarith [hr.2]) x y)]
    have hnn : 0 ≤ᵐ[(volume.restrict (Set.Ioo 0 t)).prod μ]
        fun p : ℝ × E4 => heatKernelBM 4 (t - p.1) x p.2 * s p.1 p.2 := by
      refine (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hm)).2 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact Eventually.of_forall fun y => h0 r hr y
    have hlp : ∫⁻ p, ENNReal.ofReal (heatKernelBM 4 (t - p.1) x p.2 * s p.1 p.2)
        ∂(volume.restrict (Set.Ioo 0 t)).prod μ = v t x := by
      rw [hl]
      exact lintegral_prod _ hm.ennreal_ofReal.aemeasurable
    have hi : Integrable (fun p : ℝ × E4 => heatKernelBM 4 (t - p.1) x p.2 * s p.1 p.2)
        ((volume.restrict (Set.Ioo 0 t)).prod μ) := by
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal hnn, hlp]
      exact (hfinite t).lt_top
    rw [← integral_prod _ hi, integral_eq_lintegral_of_nonneg_ae hnn hm.aestronglyMeasurable, hlp]
  refine ⟨hfinite, ?_⟩
  simp only [heq]
  exact HeatPot_continuous hx hsm hsabs

end D4
