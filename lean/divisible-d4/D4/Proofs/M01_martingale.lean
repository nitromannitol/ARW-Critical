-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
Proof of `M01_martingale` (l.496-502).

At a point the increments of `X_l` after time `k` form a Brownian motion which
is independent of the field up to time `k` at all points.  The exponential tilt
with parameter 2 removes the drift, and the killed density gives that the mean
of the gap stays where it was.  The needs are the killed density (P03),
`κ(0) = 1` (S07) and the tilt (P08).
-/
import D4.Proofs.Shared.Barrier

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

private lemma M01_martingale_intMeas {Ω : Type} [MeasurableSpace Ω] (X : ℝ≥0 → E4 → Ω → ℝ)
    (hXc : ∀ ω, Continuous fun p : ℝ≥0 × E4 => X p.1 p.2 ω) (b : ℝ) (t : ℝ≥0)
    (hXm : ∀ l : ℝ≥0, l ≤ t → ∀ x, Measurable (X l x)) (f : E4 → ℝ) (hf : Measurable f) :
    StronglyMeasurable fun ω => ∫ x, (barrierDens X b t x ω).toReal * f x := by
  have h : Measurable fun p : E4 × Ω => (barrierDens X b t p.1 p.2).toReal * f p.1 :=
    (barrierDens_measurable hXc b t hXm).ennreal_toReal.mul (hf.comp measurable_fst)
  exact h.stronglyMeasurable.integral_prod_left'

theorem M01_martingale_holds (h1 : P03_killed) (h2 : S07_kappa) (h3 : P08_tilt) :
    M01_martingale := by
  intro χ hχ Ω mΩ P _ X F hin b hb
  have hXs := hin.scale
  have hXc := hXs.continuous
  have hXm := hXs.measurable
  have hκ0 : kappa χ 0 = 1 := (h2 χ hχ).2.1
  let ℱ : Filtration ℕ mΩ :=
    { seq := fun k => barrierPast X k
      mono' := fun k k' h => barrier_past_mono X (Nat.cast_le.2 h)
      le' := fun k => barrier_past_le hXm k }
  have hDm : ∀ k : ℕ, Measurable fun p : E4 × Ω => barrierDens X b k p.1 p.2 := fun k =>
    barrierDens_measurable hXc b k fun l _ x => hXm l x
  have hDx : ∀ (k : ℕ) (x : E4), Measurable (barrierDens X b k x) := fun k x =>
    (hDm k).comp measurable_prodMk_left
  -- one step of the martingale at a point
  have hstep : ∀ (k : ℕ) (x : E4) (A : Set Ω), MeasurableSet[ℱ k] A →
      ∫⁻ ω in A, barrierDens X b ((k + 1 : ℕ) : ℝ≥0) x ω ∂P
        = ∫⁻ ω in A, barrierDens X b k x ω ∂P := by
    intro k x A hA
    have hA' : MeasurableSet[barrierPast X k] A := hA
    have hA0 : MeasurableSet A := barrier_past_le hXm k _ hA'
    set S := barrierSurv X b k x with hS
    set wt : Ω → ℝ≥0∞ := (A ∩ S).indicator
      (fun ω => ENNReal.ofReal (Real.exp (2 * X k x ω - 2 * ((k : ℝ≥0) : ℝ)))) with hwt
    set gap : Ω → ℝ := barrierGap X b k x with hgap
    set V : Ω → ℕ → ℝ := barrierIncr X k 1 x with hV
    have hVm : Measurable V := barrierIncr_measurable hXs k 1 x
    have hwtF : Measurable[barrierPast X k] wt :=
      Measurable.indicator
        (((barrier_past_meas X le_rfl x).const_mul 2).sub_const _).exp.ennreal_ofReal
        (hA'.inter (barrier_surv_meas hXc b k x))
    have hgapF : Measurable[barrierPast X k] gap := barrier_gap_meas X b k x
    have hY : Measurable fun ω => (wt ω, gap ω) :=
      (hwtF.mono (barrier_past_le hXm k) le_rfl).prodMk
        (hgapF.mono (barrier_past_le hXm k) le_rfl)
    have hYF : Measurable[barrierPast X k] fun ω => (wt ω, gap ω) := hwtF.prodMk hgapF
    have hindep : IndepFun (fun ω => (wt ω, gap ω)) V P := by
      have h := (barrier_indep_past hXs k 1 x x).comp measurable_id measurable_fst
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_left ((IndepFun_iff_Indep _ _ _).1 h) hYF.comap_le
    have hsplit : ∀ (Z : Ω → ℝ≥0∞) (ω : Ω), A.indicator
        (fun ω => S.indicator
          (fun ω => ENNReal.ofReal (Real.exp (2 * X k x ω - 2 * ((k : ℝ≥0) : ℝ)))) ω * Z ω) ω
        = wt ω * Z ω := by
      intro Z ω
      by_cases ha : ω ∈ A
      · by_cases hs : ω ∈ S
        · rw [Set.indicator_of_mem ha, hwt, Set.indicator_of_mem hs,
            Set.indicator_of_mem (show ω ∈ A ∩ S from ⟨ha, hs⟩)]
        · rw [Set.indicator_of_mem ha, hwt, Set.indicator_of_notMem hs,
            Set.indicator_of_notMem (show ω ∉ A ∩ S from fun h => hs h.2)]
      · rw [Set.indicator_of_notMem ha, hwt,
          Set.indicator_of_notMem (show ω ∉ A ∩ S from fun h => ha h.1), zero_mul]
    have hnow : ∀ ω, A.indicator (barrierDens X b k x) ω = wt ω * ENNReal.ofReal (gap ω) := by
      intro ω
      have e : barrierDens X b k x = fun ω => S.indicator
          (fun ω => ENNReal.ofReal (Real.exp (2 * X k x ω - 2 * ((k : ℝ≥0) : ℝ)))) ω
            * ENNReal.ofReal (gap ω) := funext fun ω => barrierDens_now X b k x ω
      rw [e]
      exact hsplit (fun ω => ENNReal.ofReal (gap ω)) ω
    have hnext : ∀ ω, A.indicator (barrierDens X b ((k + 1 : ℕ) : ℝ≥0) x) ω
        = wt ω * barrierFuture 1 (gap ω, V ω) := by
      intro ω
      have e : barrierDens X b ((k + 1 : ℕ) : ℝ≥0) x = fun ω => S.indicator
          (fun ω => ENNReal.ofReal (Real.exp (2 * X k x ω - 2 * ((k : ℝ≥0) : ℝ)))) ω
            * barrierFuture 1 (gap ω, V ω) := by
        funext ω
        rw [Nat.cast_add, Nat.cast_one]
        exact barrierDens_later hXc b k 1 x ω
      rw [e]
      exact hsplit (fun ω => barrierFuture 1 (gap ω, V ω)) ω
    rw [← lintegral_indicator hA0, ← lintegral_indicator hA0, lintegral_congr hnext,
      lintegral_congr hnow]
    have hΦ : Measurable fun q : (ℝ≥0∞ × ℝ) × (ℕ → ℝ) =>
        q.1.1 * barrierFuture 1 (q.1.2, q.2) :=
      (measurable_fst.comp measurable_fst).mul
        ((barrierFuture_measurable 1).comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    rw [barrier_lintegral_indep P hY hVm hindep hΦ]
    refine lintegral_congr fun ω => ?_
    dsimp only
    rw [lintegral_const_mul (wt ω) (show Measurable fun ω' => barrierFuture 1 (gap ω, V ω') from
      (barrierFuture_measurable 1).comp (measurable_const.prodMk hVm))]
    by_cases h : ω ∈ A ∩ S
    · have hm := barrier_future_mean h1 h3 P (fun s ω => X ((k : ℝ≥0) + s) x ω - X k x ω)
        (barrier_brownian hXs hκ0 k x) (fun s => (hXm _ _).sub (hXm _ _))
        (fun ω => ((barrier_pathCont hXc x ω).comp (continuous_const.add continuous_id)).sub
          continuous_const) 1 (gap ω) (barrier_gap_nonneg h.2)
      have e : ∀ ω', V ω' = fun n => X ((k : ℝ≥0) + barrierTimes 1 n) x ω' - X k x ω' :=
        fun _ => rfl
      simp only [e]
      rw [hm]
    · rw [hwt, Set.indicator_of_notMem h, zero_mul, zero_mul]
  -- the mean at a point
  have hmean : ∀ (k : ℕ) (x : E4), ∫⁻ ω, barrierDens X b k x ω ∂P = (b : ℝ≥0∞) := by
    intro k x
    induction k with
    | zero =>
      have h00 : ∀ᵐ ω ∂P, X 0 x ω = 0 := by
        have h := hXs.covariance 0 x 0 x
        rw [min_self, NNReal.coe_zero, intervalIntegral.integral_same] at h
        have hi : Integrable (fun ω => X 0 x ω * X 0 x ω) P :=
          (barrier_memLp hXs 0 x).integrable_mul (barrier_memLp hXs 0 x)
        filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg _) hi).1 h]
          with ω hω
        exact mul_self_eq_zero.1 hω
      have e : ∀ᵐ ω ∂P, barrierDens X b ((0 : ℕ) : ℝ≥0) x ω = (b : ℝ≥0∞) := by
        filter_upwards [h00] with ω hω
        rw [Nat.cast_zero]
        have hx : x ∈ {x : E4 | ∀ l : ℝ≥0, l ≤ 0 → X l x ω - 2 * (l : ℝ) ≤ (b : ℝ)} := by
          intro l hl
          rw [nonpos_iff_eq_zero] at hl
          rw [hl, hω]
          simp
        rw [barrierDens, Set.indicator_of_mem hx, hω]
        simp
      rw [lintegral_congr_ae e, lintegral_const, measure_univ, mul_one]
    | succ k ih =>
      have h := hstep k x Set.univ MeasurableSet.univ
      rw [setLIntegral_univ, setLIntegral_univ] at h
      rw [h, ih]
  refine ⟨ℱ, fun f hf hfc => ?_⟩
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfc
  set M : ℕ → Ω → ℝ := fun k ω => ∫ x, f x ∂approxMeasure X b k ω with hM
  have hMeq : ∀ k ω, M k ω = ∫ x, (barrierDens X b k x ω).toReal * f x := by
    intro k ω
    simp only [hM, barrier_approxMeasure]
    rw [integral_withDensity_eq_integral_toReal_smul
      (show Measurable fun x => barrierDens X b k x ω from (hDm k).comp measurable_prodMk_right)
      (Eventually.of_forall fun x => barrierDens_lt_top X b k x ω)]
    rfl
  have hprod : ∀ k : ℕ, Integrable (fun p : E4 × Ω =>
      (barrierDens X b k p.1 p.2).toReal * f p.1) (volume.prod P) := by
    intro k
    have hm : Measurable fun p : E4 × Ω => (barrierDens X b k p.1 p.2).toReal * f p.1 :=
      (hDm k).ennreal_toReal.mul (hf.measurable.comp measurable_fst)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hm.enorm.aemeasurable]
    have hle : ∀ x, ∫⁻ ω, ‖(barrierDens X b k x ω).toReal * f x‖ₑ ∂P
        ≤ (b : ℝ≥0∞) * ‖f x‖ₑ := by
      intro x
      have h : ∀ ω, ‖(barrierDens X b k x ω).toReal * f x‖ₑ
          ≤ barrierDens X b k x ω * ‖f x‖ₑ := by
        intro ω
        rw [enorm_mul, Real.enorm_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul' ENNReal.ofReal_toReal_le le_rfl
      refine (lintegral_mono h).trans_eq ?_
      rw [lintegral_mul_const _ (hDx k x), hmean]
    refine (lintegral_mono hle).trans_lt ?_
    rw [lintegral_const_mul _ hf.measurable.enorm]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top b) hfi.hasFiniteIntegral
  have hMint : ∀ k, Integrable (M k) P := fun k =>
    (hprod k).integral_prod_right.congr (Eventually.of_forall fun ω => (hMeq k ω).symm)
  have hset : ∀ (k : ℕ) (A : Set Ω), ∫ ω in A, M k ω ∂P
      = ∫ x, (∫⁻ ω in A, barrierDens X b k x ω ∂P).toReal * f x := by
    intro k A
    have hr : Integrable (Function.uncurry fun x ω =>
        (barrierDens X b k x ω).toReal * f x) (volume.prod (P.restrict A)) := by
      have h := (hprod k).restrict (s := Set.univ ×ˢ A)
      rwa [← Measure.prod_restrict, Measure.restrict_univ] at h
    simp_rw [hMeq]
    rw [← integral_integral_swap hr]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [integral_mul_const, integral_toReal (hDx k x).aemeasurable
      (Eventually.of_forall fun ω => barrierDens_lt_top X b k x ω)]
  refine ⟨?_, fun k => ?_⟩
  · refine martingale_of_setIntegral_eq_succ (fun k => ?_) hMint fun k A hA => ?_
    · have e : M k = fun ω => ∫ x, (barrierDens X b k x ω).toReal * f x :=
        funext (hMeq k)
      rw [e]
      exact @M01_martingale_intMeas Ω (ℱ k) X hXc b k
        (fun l hl x => barrier_past_meas X hl x) f hf.measurable
    · rw [hset, hset]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [hstep k x A hA]
  · have h := hset k Set.univ
    rw [setIntegral_univ] at h
    show ∫ ω, M k ω ∂P = _
    rw [h, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [setLIntegral_univ, hmean, ENNReal.toReal_natCast]

end D4
