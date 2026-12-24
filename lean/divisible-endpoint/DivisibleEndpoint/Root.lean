/-
The goal from the pieces. The masses below `-M` are raised to `-M`, the pieces bound the
expected supremum of the payoff, and the representation of the odometer by optimal stopping
of the walk, from the library `RWRS`, gives the odometer.
-/
import DivisibleEndpoint.Statements
import RWRS.Support.SubStab
import RWRS.Support.SubTrunc
import RWRS.Support.SubStop
import RWRS.Support.SubPolyPrep

open MeasureTheory RWRS.Support
open scoped ENNReal

namespace DivisibleEndpoint

universe u

/-- The expected odometer is at most the expected supremum of the payoff. -/
private lemma odometer_le_payoff {V : Type u} {G : SimpleGraph V} [G.LocallyFinite]
    [Infinite V] [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (hG : G.Connected) (ν : Measure ℝ) [IsProbabilityMeasure ν] (v : V) :
    ∫⁻ σ, RWRS.odometerLimit G σ v ∂(RWRS.iidLaw V ν)
      ≤ ∫⁻ z, RWRS.supPayoff G z.1 z.2
          ∂(RWRS.jointLaw G (ν.map (fun z : ℝ => z - 1)) v) := by
  classical
  have : IsProbabilityMeasure (RWRS.walkLaw G v) := by rw [walkLaw_eq_lib]; infer_instance
  set ν' : Measure ℝ := ν.map (fun z : ℝ => z - 1) with hν'def
  have : IsProbabilityMeasure ν' := by rw [hν'def]; infer_instance
  have hstep : ∀ σ : V → ℝ, RWRS.odometerLimit G σ v
      ≤ ∫⁻ X, RWRS.supPayoff G (RWRS.excess σ) X ∂(RWRS.walkLaw G v) := fun σ => by
    rw [RWRS.Frozen.rwInfinite hG σ v]
    exact supStopValue_le_lintegral_supPayoff hG _ v
  have hmap : (RWRS.iidLaw V ν).map (fun σ : V → ℝ => RWRS.excess σ) = RWRS.iidLaw V ν' :=
    iidLaw_map ν (measurable_id.sub_const 1)
  have hmeas : Measurable fun ξ : V → ℝ =>
      ∫⁻ X, RWRS.supPayoff G ξ X ∂(RWRS.walkLaw G v) :=
    measurable_supPayoff_prod.lintegral_prod_right'
  have hexc : Measurable fun σ : V → ℝ => RWRS.excess σ :=
    Measurable.of_eval fun w => (measurable_pi_apply w).sub_const 1
  refine le_trans (lintegral_mono hstep) (le_of_eq ?_)
  rw [← lintegral_map hmeas hexc, hmap, RWRS.jointLaw,
    lintegral_prod _ measurable_supPayoff_prod.aemeasurable]

/-- **The goal from the pieces.** -/
theorem root (h1 : SixthMoment.{u}) (h2 : WalkPowers.{u})
    (h3 : SixthMoment.{u} → SceneryTail.{u}) (h4 : TruncMoments) (h5 : SeriesSum)
    (h6 : CoreAssembly.{u}) : Goal.{u} := by
  intro V G _ _ _ _ hG d hd ν hν hmean hmom
  have := hν
  have : Countable V := countable_of_connected hG
  set ν' : Measure ℝ := ν.map (fun z : ℝ => z - 1) with hν'def
  have : IsProbabilityMeasure ν' := by rw [hν'def]; infer_instance
  have hmean' : RWRS.extMean ν' < 0 := extMean_map_sub_one_lt ν hmean
  have hmom' : RWRS.posMoment ν' 3 ≠ ⊤ :=
    ne_top_of_le_ne_top hmom (posMoment_map_sub_one_le ν (by norm_num))
  obtain ⟨M, hM, habs, m, hm, hmneg⟩ := exists_lowTrunc ν' (by norm_num) hmom' hmean'
  set ρ : Measure ℝ := ν'.map (lowTrunc M) with hρdef
  have : IsProbabilityMeasure ρ := by rw [hρdef]; infer_instance
  have hlow : ∀ᵐ z ∂ρ, -M ≤ z :=
    (ae_map_iff (measurable_lowTrunc M).aemeasurable measurableSet_Ici).2
      (ae_of_all _ fun z => le_max_right _ _)
  have hcube : Integrable (fun z : ℝ => |z| ^ 3) ρ := by
    refine ⟨(measurable_id.abs.pow_const 3).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => by positivity)]
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun z => ?_)) habs.lt_top
    rw [← Real.rpow_natCast |z| 3]
    norm_num
  have hint : Integrable (fun z : ℝ => z) ρ := by
    refine Integrable.mono' ((integrable_const 1).add hcube) aestronglyMeasurable_id
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    show |z| ≤ 1 + |z| ^ 3
    rcases le_total |z| 1 with h | h
    · have := pow_nonneg (abs_nonneg z) 3
      linarith
    · have := le_self_pow₀ h (by norm_num : (3 : ℕ) ≠ 0)
      linarith
  have hposρ : RWRS.posPart ρ ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun z => ?_) hint.hasFiniteIntegral)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (Real.le_norm_self z)
  have hnegρ : RWRS.negPart ρ ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun z => ?_) hint.hasFiniteIntegral)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (by rw [Real.norm_eq_abs]; exact neg_le_abs z)
  have hmρ : ∫ z, z ∂ρ = m := by
    rw [extMean_eq_coe hposρ hnegρ] at hm
    rw [integral_id_eq hint]
    exact_mod_cast hm
  obtain ⟨B, hB, hbound⟩ :=
    h6 h2 (h3 h1) h4 h5 hG d hd ρ inferInstance M m hlow hcube hmρ hmneg
  have hv : ∀ v : V, ∫⁻ σ, RWRS.odometerLimit G σ v ∂(RWRS.iidLaw V ν) ≤ B := fun v => by
    refine le_trans (odometer_le_payoff hG ν v) (le_trans ?_ (hbound v))
    have := lintegral_supPayoff_rpow_le_lowTrunc (G := G) ν' (M := M) (q := 1) zero_le_one v
    simpa only [ENNReal.rpow_one] using this
  have : IsProbabilityMeasure (RWRS.iidLaw V ν) := instIsProbabilityMeasureIid ν
  exact ⟨ne_top_of_le_ne_top hB (iSup_le hv),
    measure_stabilizes_eq_one_of_lintegral hG _ fun v => ne_top_of_le_ne_top hB (hv v)⟩

end DivisibleEndpoint
