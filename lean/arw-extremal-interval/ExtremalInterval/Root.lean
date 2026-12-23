/-
`AnswerNoAtRateHalf` from the steps of `Pieces.lean`. Each step is a hypothesis here; nothing else is
assumed.
-/
import ExtremalInterval.Pieces

open MeasureTheory Filter
open scoped Topology NNReal ENNReal

namespace ArwExtremal

theorem answerNo_of_pieces
    (hVisits : pVisitsOdo) (hMono : pMono) (hTranslate : pTranslate) (hXGlue : pXGlue)
    (hMeas : pMeasurable) (hLaw : pLaw) (hStab : pStabilize) (hBal : pBalance)
    (hStableQ : pStableQuota) (hQuota : pQuota) (hYBound : pYBound) (hYGlue : pYGlue)
    (hXLim : pXLimExists) (hYLim : pYLimExists) (hTwo : pTwoSite) (hXVal : pXValue)
    (hSweep : pSweepSpec) (hDesign : pDesign) (hRefl : pReflect) (hBlock : pBlockLaw)
    (hLost : pLostLaw) (hRev : pReverse) (hUnb : pUnbounded) (hChain : pChain)
    (hYMean : pYMean) : AnswerNoAtRateHalf := by
  have xglue : XGlueClaim := hXGlue hMono hTranslate
  have meas : MeasurableClaim := hMeas hVisits
  have sq : StableQuotaClaim := hStableQ hBal
  have quota : QuotaClaim := hQuota hBal
  have ybound : YBoundClaim := hYBound hStab hBal sq hLaw
  have yglue : YGlueClaim := hYGlue hTranslate hBal sq quota hStab ybound hLaw
  have xlim : XLimExistsClaim := hXLim xglue meas hLaw
  have ylim : YLimExistsClaim := hYLim yglue ybound meas hLaw
  have xval : XValueClaim := hXVal xglue meas hLaw xlim (hTwo meas xglue hLaw)
  have design : DesignClaim := hDesign quota hSweep
  have lost : LostLawClaim := hLost hBlock hSweep
  have chainc : ChainClaim := hChain hRev hUnb
  have ymean : YMeanClaim := hYMean design hBlock lost hRefl chainc ybound meas hLaw
  intro lam hlam
  have h0 : 0 < lam := by linarith
  obtain ⟨x, hx, hxle⟩ := xval lam h0
  have : IsProbabilityMeasure (instrMeasure lam) := (hLaw lam h0).1
  -- the second limit: a bounded limit whose mean is one
  set f : ℕ → Instrs → ℝ := fun n I => (Yn n I : ℝ) / n with hf
  set L : Instrs → ℝ := fun I => limsup (fun n => f n I) atTop with hL
  have hfm : ∀ n, Measurable (f n) := fun n =>
    ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (meas n).2).div_const _
  have hLm : Measurable L := Measurable.limsup hfm
  have hlim : ∀ᵐ I ∂instrMeasure lam, Tendsto (fun n => f n I) atTop (𝓝 (L I)) := by
    filter_upwards [ylim lam h0] with I hI
    obtain ⟨c, hc⟩ := hI
    have : L I = c := hc.limsup_eq
    rw [this]
    exact hc
  have hbd : ∀ᵐ I ∂instrMeasure lam, ∀ n, f n I ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [ybound lam h0] with I hI n
    refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
    exact div_le_one_of_le₀ (Nat.cast_le.2 (hI n).1) (Nat.cast_nonneg _)
  have hdct : Tendsto (fun n => ∫ I, f n I ∂instrMeasure lam) atTop (𝓝 (∫ I, L I ∂instrMeasure lam)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (hfm n).aestronglyMeasurable) (integrable_const _) (fun n => ?_) hlim
    filter_upwards [hbd] with I hI
    rw [Real.norm_of_nonneg (hI n).1]
    exact (hI n).2
  have hint1 : ∫ I, L I ∂instrMeasure lam = 1 := by
    refine tendsto_nhds_unique hdct ?_
    refine (ymean lam hlam).congr fun n => ?_
    exact (integral_div _ _).symm
  have hL01 : ∀ᵐ I ∂instrMeasure lam, L I ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hlim, hbd] with I hI hI'
    exact isClosed_Icc.mem_of_tendsto hI (Eventually.of_forall hI')
  have hLi : Integrable L (instrMeasure lam) := by
    refine Integrable.of_bound hLm.aestronglyMeasurable 1 ?_
    filter_upwards [hL01] with I hI
    rw [Real.norm_of_nonneg hI.1]
    exact hI.2
  have hone : ∀ᵐ I ∂instrMeasure lam, L I = 1 := by
    have hz : ∫ I, (1 - L I) ∂instrMeasure lam = 0 := by
      rw [integral_sub (integrable_const _) hLi, hint1]
      simp
    have hnn : 0 ≤ᵐ[instrMeasure lam] fun I => 1 - L I := by
      filter_upwards [hL01] with I hI
      exact sub_nonneg.2 hI.2
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn ((integrable_const _).sub hLi)).1 hz] with I hI
    have : 1 - L I = 0 := hI
    linarith
  have hy : ∀ᵐ I ∂instrMeasure lam, Tendsto (fun n : ℕ => (Yn n I : ℝ) / n) atTop (𝓝 1) := by
    filter_upwards [hlim, hone] with I hI h1
    rw [h1] at hI
    exact hI
  have hx1 : x < 1 := by
    have : 0 < 1 / (4 * (1 + lam)) := by positivity
    linarith
  refine ⟨x, 1, ⟨hx, hy⟩, hx1, rfl, fun h => ?_⟩
  have := h.1.trans h.2.symm
  linarith

end ArwExtremal
