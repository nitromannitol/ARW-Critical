/-
Two Fourier facts used for the energies of the fields: Plancherel as lower integrals,
and the split of `∫ (1+|2πξ|²)^{-r} G` at a frequency `ρ`.
-/
import D4.Statements
import LatticeProb.Analysis.Sobolev.PlancherelPackaging

open MeasureTheory
open LatticeProb.Sobolev
open scoped ENNReal NNReal Topology FourierTransform

namespace D4

/-- Plancherel for a function in `L¹ ∩ L²`, as lower integrals. -/
lemma lintegral_fourier_sq {F : E4 → ℂ} (hF2 : MemLp F 2 volume) (hF1 : Integrable F) :
    ∫⁻ ξ, ‖𝓕 F ξ‖ₑ ^ 2 = ∫⁻ z, ‖F z‖ₑ ^ 2 := by
  have h := Lp.norm_fourier_eq (hF2.toLp F)
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (fourier_toLp_ae_eq hF2 hF1),
    eLpNorm_congr_ae hF2.coeFn_toLp] at h
  have hfin : eLpNorm (𝓕 F) 2 volume ≠ ∞ :=
    (eLpNorm_congr_ae (fourier_toLp_ae_eq hF2 hF1)) ▸ Lp.eLpNorm_ne_top _
  have h' : eLpNorm (𝓕 F) 2 volume = eLpNorm F 2 volume :=
    (ENNReal.toReal_eq_toReal_iff' hfin hF2.eLpNorm_ne_top).1 h
  have hFm : AEStronglyMeasurable (𝓕 F) volume :=
    (Lp.aestronglyMeasurable _).congr (fourier_toLp_ae_eq hF2 hF1)
  have key : ∀ G : E4 → ℂ, AEStronglyMeasurable G volume →
      eLpNorm G 2 volume ^ 2 = ∫⁻ z, ‖G z‖ₑ ^ 2 := by
    intro G hG
    have := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (f := G) (p := 2) two_ne_zero hG
    simpa using this
  rw [← key _ hFm, ← key _ hF2.aestronglyMeasurable, h']

/-- The split of the frequencies: `G` bounded by `B1` at low and by its integral `B2`
at high frequencies. -/
lemma lintegral_freq_split {G : E4 → ℝ≥0∞} (hG : Measurable G) {B1 B2 : ℝ≥0∞}
    (h1 : ∀ ξ, G ξ ≤ B1) (h2 : ∫⁻ ξ, G ξ ≤ B2) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    ∫⁻ ξ : E4, ENNReal.ofReal ((1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (-r)) * G ξ
      ≤ B1 * (ENNReal.ofReal (ρ ^ 4) * volume (Metric.ball (0 : E4) 1))
        + ENNReal.ofReal ((ρ ^ 2) ^ (-r)) * B2 := by
  have hpt : ∀ ξ : E4, ENNReal.ofReal ((1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (-r)) * G ξ
      ≤ (Metric.closedBall (0 : E4) ρ).indicator (fun _ => B1) ξ
        + ENNReal.ofReal ((ρ ^ 2) ^ (-r)) * G ξ := by
    intro ξ
    by_cases h : ξ ∈ Metric.closedBall (0 : E4) ρ
    · rw [Set.indicator_of_mem h]
      refine le_add_right ?_
      have hw : (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (-r) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg _))
          (by linarith)
      exact (mul_le_mul' (ENNReal.ofReal_le_one.2 hw) (h1 ξ)).trans (one_mul _).le
    · rw [Set.indicator_of_notMem h, zero_add]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      rw [mem_closedBall_zero_iff, not_le] at h
      refine Real.rpow_le_rpow_of_nonpos (pow_pos hρ 2) ?_ (by linarith)
      have h3 : ρ ≤ 2 * Real.pi * ‖ξ‖ :=
        h.le.trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.pi_gt_three]))
      exact (pow_le_pow_left₀ hρ.le h3 2).trans (le_add_of_nonneg_left zero_le_one)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left (measurable_const.indicator measurableSet_closedBall),
    lintegral_indicator_const measurableSet_closedBall,
    lintegral_const_mul _ hG, Measure.addHaar_closedBall volume (0 : E4) hρ.le,
    finrank_euclideanSpace_fin]
  exact add_le_add le_rfl (mul_le_mul' le_rfl h2)

end D4
