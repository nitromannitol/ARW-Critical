/-
The exponential moment of the odometer.  The odometer depends on the masses in a finite box, so
in standard normal coordinates it is a Lipschitz function of finitely many Gaussian variables.
-/
import D4.Stage3.Pieces
import Sandpile.Support.SceneryBridge
import Sandpile.Support.FiniteCoord
import Sandpile.Support.TightD4Covariance

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

theorem CN3_transfer_holds : CN3_transfer := by
  intro hg hL ν hν j x l
  set s := Sandpile.boxFinset x j with hs
  set γ : Measure ℝ := gaussianReal 0 (ν ^ 2).toNNReal with hγ
  set f : (Fin s.card → ℝ) → ℝ :=
    fun z => Sandpile.odometerOf (Sandpile.siteExtend s fun i => ν * z i) j x with hf
  set T : (Z4 → ℝ) → Fin s.card → ℝ :=
    fun σ i => ν⁻¹ * Sandpile.scenery 4 σ (Sandpile.siteEnum s i) with hT
  -- the standard normal coordinates of the masses in the box
  have hscen : MeasurePreserving (Sandpile.scenery 4) (massesLaw ν)
      (LatticeProb.iidLaw 4 γ) :=
    ⟨Sandpile.measurable_scenery 4,
      Sandpile.map_scenery_centeredMassLaw 4 γ (by norm_num)⟩
  have hpick : MeasurePreserving (fun ω : Z4 → ℝ => fun i => ω (Sandpile.siteEnum s i))
      (LatticeProb.iidLaw 4 γ) (Measure.pi fun _ : Fin s.card => γ) :=
    LatticeProb.measurePreserving_pick 4 γ _ (Sandpile.siteEnum_injective s)
  have hscale : γ.map (fun y => ν⁻¹ * y) = gaussianReal 0 1 := by
    rw [hγ, gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.coe_injective
    push_cast
    rw [Real.coe_toNNReal _ (sq_nonneg ν)]
    field_simp
  have hmul : MeasurePreserving (fun z : Fin s.card → ℝ => fun i => ν⁻¹ * z i)
      (Measure.pi fun _ : Fin s.card => γ) (stdPi s.card) :=
    measurePreserving_pi _ _ fun _ => ⟨measurable_const_mul _, hscale⟩
  have hTm : MeasurePreserving T (massesLaw ν) (stdPi s.card) :=
    hmul.comp (hpick.comp hscen)
  have hu : ∀ σ : Z4 → ℝ, Sandpile.odometer σ j x = f (T σ) := by
    intro σ
    have h1 : (fun i => ν * T σ i) =
        fun i => Sandpile.scenery 4 σ (Sandpile.siteEnum s i) := by
      funext i
      simp only [hT, mul_inv_cancel_left₀ hν.ne']
    rw [hf]
    simp only [h1]
    rw [Sandpile.odometer_eq_odometerOf]
    exact (Sandpile.sceneryOdometer_pick (s := s) (t := j) (x := x) subset_rfl _).symm
  -- the Lipschitz bound in the standard normal coordinates
  have hG : 0 ≤ greenSum j :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Sandpile.heatKernel_nonneg _ _ _
  have hfu : ∀ z : Fin s.card → ℝ,
      Sandpile.odometer (fun w => 1 + 8 * (ν * Sandpile.siteExtend s z w)) j x = f z := by
    intro z
    have h1 : Sandpile.scenery 4 (fun w => 1 + 8 * (ν * Sandpile.siteExtend s z w)) =
        Sandpile.siteExtend s fun i => ν * z i := by
      funext w
      have h2 : ν * Sandpile.siteExtend s z w = Sandpile.siteExtend s (fun i => ν * z i) w := by
        unfold Sandpile.siteExtend
        split_ifs <;> simp
      rw [← h2]
      simp only [Sandpile.scenery]
      push_cast
      ring
    rw [Sandpile.odometer_eq_odometerOf, h1]
  have hlip : EuclLip (ν * Real.sqrt (greenSum j)) f := by
    intro z z'
    have hzero : ∀ w ∉ s, (Sandpile.siteExtend s z w - Sandpile.siteExtend s z' w) ^ 2 = 0 := by
      intro w hw
      simp [Sandpile.siteExtend, hw]
    have hsum : ∑' w, (Sandpile.siteExtend s z w - Sandpile.siteExtend s z' w) ^ 2 =
        ∑ i, (z i - z' i) ^ 2 := by
      rw [tsum_eq_sum hzero, ← Sandpile.sum_siteEnum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h : ∀ y : Fin s.card → ℝ, Sandpile.siteExtend s y (Sandpile.siteEnum s i) = y i := by
        intro y
        simp [Sandpile.siteExtend, Sandpile.siteEnum]
      rw [h, h]
    have h := hL.1 ν hν j x (Sandpile.siteExtend s z) (Sandpile.siteExtend s z')
      (summable_of_ne_finset_zero hzero)
    rwa [hfu, hfu, hsum] at h
  obtain ⟨-, hexp⟩ := hg s.card f _ (mul_nonneg hν.le (Real.sqrt_nonneg _)) hlip
  obtain ⟨hint, hle⟩ := hexp l
  have hfm : Measurable f :=
    (Sandpile.measurable_odometerOf j x).comp <| (Sandpile.measurable_siteExtend s).comp <|
      Measurable.of_eval fun i => measurable_const.mul (measurable_pi_apply i)
  have htr : ∀ g : (Fin s.card → ℝ) → ℝ, Measurable g →
      ∫ σ, g (T σ) ∂massesLaw ν = ∫ z, g z ∂stdPi s.card := by
    intro g hgm
    rw [← hTm.map_eq, integral_map hTm.measurable.aemeasurable hgm.aestronglyMeasurable]
  have hmean : ∫ w, f w ∂stdPi s.card = Sandpile.meanOdometer (massesLaw ν) j := by
    rw [← htr f hfm]
    simp only [← hu]
    exact Sandpile.Support.integral_odometer_eq (d := 4) γ (by norm_num) j x
  have hem : Measurable fun z => Real.exp (l * (f z - ∫ w, f w ∂stdPi s.card)) :=
    ((hfm.sub_const _).const_mul l).exp
  rw [hmean] at hint hle hem
  refine ⟨?_, ?_⟩
  · simp only [hu]
    exact hTm.integrable_comp_of_integrable hint
  · simp only [hu]
    rw [htr _ hem]
    refine hle.trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hG]

end D4
