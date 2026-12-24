-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
eq:return (l.666-682).  Under the tilt at time `n` the event at one site is an
event for one Brownian path: below the curve up to `n`, not too low at `n`, above
`b` somewhere in `[k, k+1]`.  It is cut according to the size `j` of the path on
the unit interval; the past, the unit interval and the future are independent, and
`eq:curve` is used on the past and on the future.
-/
import D4.Pieces.Walk
import D4.Pieces.Scales
import LatticeProb.Gauss.BrownianCont
import LatticeProb.Prob.BrownianPathLaws.BrownianMax
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Process.FiniteDimensionalLaws

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- The first two moments of a finite linear combination. -/
private lemma W08_return_moments {Ω ι : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {Z : ι → Ω → ℝ} (hZ : ∀ i, MemLp (Z i) 2 Q)
    (hZ0 : ∀ i, ∫ ω, Z i ω ∂Q = 0) (I : Finset ι) (c : I → ℝ) :
    (∫ ω, (∑ k : I, Z k.1 ω * c k) ∂Q = 0) ∧
    (∫ ω, (∑ k : I, Z k.1 ω * c k) ^ 2 ∂Q
      = ∑ k : I, ∑ l : I, c k * c l * ∫ ω, Z k.1 ω * Z l.1 ω ∂Q) := by
  constructor
  · rw [integral_finsetSum _ fun k _ => ((hZ _).integrable one_le_two).mul_const _]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [integral_mul_const, hZ0, zero_mul]
  · have hsq : ∀ ω, (∑ k : I, Z k.1 ω * c k) ^ 2
        = ∑ k : I, ∑ l : I, c k * c l * (Z k.1 ω * Z l.1 ω) := by
      intro ω
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have hint : ∀ k l : I, Integrable (fun ω => c k * c l * (Z k.1 ω * Z l.1 ω)) Q :=
      fun k l => ((hZ _).integrable_mul (hZ _)).const_mul _
    simp only [hsq]
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint k l]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => hint k l]
    exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _

/-- Two centred Gaussian processes with the same covariance have the same law. -/
private lemma W08_return_identDistrib {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ι → Ω → ℝ} {Y : ι → Ω' → ℝ} (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y P')
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ i, Measurable (Y i))
    (hX0 : ∀ i, ∫ ω, X i ω ∂P = 0) (hY0 : ∀ i, ∫ ω, Y i ω ∂P' = 0)
    (hcov : ∀ i j, ∫ ω, X i ω * X j ω ∂P = ∫ ω, Y i ω * Y j ω ∂P') :
    IdentDistrib (fun ω i => X i ω) (fun ω i => Y i ω) P P' := by
  classical
  have hXmem : ∀ i, MemLp (X i) 2 P := fun i => (hX.hasGaussianLaw_eval i).memLp_two
  have hYmem : ∀ i, MemLp (Y i) 2 P' := fun i => (hY.hasGaussianLaw_eval i).memLp_two
  have hXm' : Measurable fun ω i => X i ω := Measurable.of_eval hXm
  have hYm' : Measurable fun ω i => Y i ω := Measurable.of_eval hYm
  suffices heq : ∀ I : Finset ι, P.map (fun ω => I.restrict (fun i => X i ω))
      = P'.map (fun ω => I.restrict (fun i => Y i ω)) by
    have h1 := isProjectiveLimit_map (P := P) (X := X) hXm'.aemeasurable
    have h2 := isProjectiveLimit_map (P := P') (X := Y) hYm'.aemeasurable
    simp_rw [heq] at h1
    exact ⟨hXm'.aemeasurable, hYm'.aemeasurable, h1.unique h2⟩
  intro I
  have hXI : Measurable fun ω => I.restrict (fun i => X i ω) :=
    (Finset.measurable_restrict _).comp hXm'
  have hYI : Measurable fun ω => I.restrict (fun i => Y i ω) :=
    (Finset.measurable_restrict _).comp hYm'
  have : IsGaussian (P.map fun ω => I.restrict (fun i => X i ω)) :=
    (hX.hasGaussianLaw I).isGaussian_map
  have : IsGaussian (P'.map fun ω => I.restrict (fun i => Y i ω)) :=
    (hY.hasGaussianLaw I).isGaussian_map
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  set c : I → ℝ := fun k => L (Pi.single k 1) with hc
  have hLc : ∀ y : I → ℝ, L y = ∑ k, y k * c k := by
    intro y
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (Pi.single k (y k) : I → ℝ) = y k • Pi.single k 1 := by
      rw [← Pi.single_smul', smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul]
  have hLX : ∀ ω, L (I.restrict (fun i => X i ω)) = ∑ k : I, X k.1 ω * c k := fun ω => hLc _
  have hLY : ∀ ω, L (I.restrict (fun i => Y i ω)) = ∑ k : I, Y k.1 ω * c k := fun ω => hLc _
  have kX := W08_return_moments hXmem hX0 I c
  have kY := W08_return_moments hYmem hY0 I c
  have hmX : ∫ z, L z ∂(P.map fun ω => I.restrict (fun i => X i ω)) = 0 := by
    rw [integral_map hXI.aemeasurable L.continuous.aestronglyMeasurable]
    simp only [hLX]
    exact kX.1
  have hmY : ∫ z, L z ∂(P'.map fun ω => I.restrict (fun i => Y i ω)) = 0 := by
    rw [integral_map hYI.aemeasurable L.continuous.aestronglyMeasurable]
    simp only [hLY]
    exact kY.1
  have hvX : variance L (P.map fun ω => I.restrict (fun i => X i ω))
      = ∑ k : I, ∑ l : I, c k * c l * ∫ ω, X k.1 ω * X l.1 ω ∂P := by
    rw [variance_map L.continuous.aemeasurable hXI.aemeasurable,
      variance_of_integral_eq_zero (L.continuous.measurable.comp hXI).aemeasurable
        (by simp only [Function.comp_apply, hLX]; exact kX.1)]
    simp only [Function.comp_apply, hLX]
    exact kX.2
  have hvY : variance L (P'.map fun ω => I.restrict (fun i => Y i ω))
      = ∑ k : I, ∑ l : I, c k * c l * ∫ ω, Y k.1 ω * Y l.1 ω ∂P' := by
    rw [variance_map L.continuous.aemeasurable hYI.aemeasurable,
      variance_of_integral_eq_zero (L.continuous.measurable.comp hYI).aemeasurable
        (by simp only [Function.comp_apply, hLY]; exact kY.1)]
    simp only [Function.comp_apply, hLY]
    exact kY.2
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    IsGaussian.map_eq_gaussianReal L, IsGaussian.map_eq_gaussianReal L, hmX, hmY, hvX, hvY]
  simp only [hcov]

/-- A continuous path bounded by a continuous function at the rational times of
`[0, c]` is bounded by it on `[0, c]`. -/
private lemma W08_return_dense {f g : ℝ≥0 → ℝ} {c : ℝ≥0} (hf : Continuous f)
    (hg : Continuous fun u => g (min u c))
    (H : ∀ q : ℚ, f (min (q : ℝ).toNNReal c) ≤ g (min (q : ℝ).toNNReal c)) :
    ∀ u ≤ c, f u ≤ g u := by
  intro u hu
  have hd : DenseRange fun q : ℚ => (q : ℝ).toNNReal := by
    have hs : Function.Surjective Real.toNNReal := fun x => ⟨x, Real.toNNReal_coe⟩
    exact hs.denseRange.comp Rat.denseRange_cast continuous_real_toNNReal
  have hset : IsClosed {u : ℝ≥0 | f (min u c) ≤ g (min u c)} :=
    isClosed_le (hf.comp (continuous_id.min continuous_const)) hg
  have := hd.induction_on (p := fun t => f (min t c) ≤ g (min t c)) u hset H
  rwa [min_eq_left hu] at this

/-- Independence allows to integrate one variable at a time. -/
private lemma W08_return_indep {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (h : IndepFun X Y P) (hX : Measurable X) (hY : Measurable Y) {S : Set (α × β)}
    (hS : MeasurableSet S) (c : ℝ≥0∞) {A : Set α} (hA : MeasurableSet A)
    (hSA : ∀ a b, (a, b) ∈ S → a ∈ A)
    (hc : ∀ a ∈ A, P {ω | (a, Y ω) ∈ S} ≤ c) :
    P {ω | (X ω, Y ω) ∈ S} ≤ c * P {ω | X ω ∈ A} := by
  have h1 : P {ω | (X ω, Y ω) ∈ S} = (P.map fun ω => (X ω, Y ω)) S :=
    (Measure.map_apply (hX.prodMk hY) hS).symm
  have h2 : ∀ a, (P.map Y) (Prod.mk a ⁻¹' S) ≤ A.indicator (fun _ => c) a := by
    intro a
    by_cases ha : a ∈ A
    · rw [Set.indicator_of_mem ha, Measure.map_apply hY (measurable_prodMk_left hS)]
      exact hc a ha
    · have : Prod.mk a ⁻¹' S = ∅ :=
        Set.eq_empty_of_forall_notMem fun b hb => ha (hSA a b hb)
      simp [this]
  rw [h1, (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 h,
    Measure.prod_apply hS]
  refine (lintegral_mono h2).trans ?_
  rw [lintegral_indicator_const hA, Measure.map_apply hX hA]
  rfl

/-- `eq:curve` used for the probability that the final gap is at most `R`. -/
private lemma W08_return_gap {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : ∀ t, Measurable (W t)) {C : ℝ}
    (H : ∀ (n B d : ℝ) (s t : ℝ≥0), (s : ℝ) + 1 ≤ t → (t : ℝ) ≤ n → 0 ≤ d →
      ∀ g : ℝ → ℝ≥0∞, Measurable g →
        ∫⁻ ω in {ω | ∀ u ≤ t - s, curve n B s - d + W u ω ≤ curve n B (s + u)},
            g (curve n B t - (curve n B s - d + W (t - s) ω)) ∂P ≤
          ∫⁻ r in Set.Ioi 0,
            ENNReal.ofReal (C * (1 + d) * (1 + r) * (1 + ((t : ℝ) - s)) ^ (-(3 : ℝ) / 2)) * g r)
    (n B d R : ℝ) (s t : ℝ≥0) (hst : (s : ℝ) + 1 ≤ t) (htn : (t : ℝ) ≤ n) (hd : 0 ≤ d)
    (hR : 0 ≤ R) :
    P {ω | (∀ u ≤ t - s, curve n B s - d + W u ω ≤ curve n B (s + u)) ∧
        curve n B t - (curve n B s - d + W (t - s) ω) ≤ R} ≤
      ENNReal.ofReal (max C 0 * (1 + d) * (1 + R) * R *
        (1 + ((t : ℝ) - s)) ^ (-(3 : ℝ) / 2)) := by
  set E : Set Ω := {ω | ∀ u ≤ t - s, curve n B s - d + W u ω ≤ curve n B (s + u)}
  set T : Set Ω := {ω | curve n B t - (curve n B s - d + W (t - s) ω) ≤ R}
  have hT : MeasurableSet T :=
    measurableSet_le (measurable_const.sub (measurable_const.add (hW _))) measurable_const
  have h0 : (0 : ℝ) ≤ (1 + ((t : ℝ) - s)) ^ (-(3 : ℝ) / 2) :=
    Real.rpow_nonneg (by linarith) _
  have h1 := H n B d s t hst htn hd ((Set.Iic R).indicator 1)
    (measurable_one.indicator measurableSet_Iic)
  have h2 : ∫⁻ ω in E, (Set.Iic R).indicator (1 : ℝ → ℝ≥0∞)
      (curve n B t - (curve n B s - d + W (t - s) ω)) ∂P = P (T ∩ E) := by
    have : (fun ω => (Set.Iic R).indicator (1 : ℝ → ℝ≥0∞)
        (curve n B t - (curve n B s - d + W (t - s) ω))) = T.indicator 1 := by
      funext ω
      by_cases h : ω ∈ T
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show _ ∈ Set.Iic R from h)]
        rfl
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show _ ∉ Set.Iic R from h)]
    rw [this, lintegral_indicator_one hT, Measure.restrict_apply hT]
  have h3 : {ω | (∀ u ≤ t - s, curve n B s - d + W u ω ≤ curve n B (s + u)) ∧
      curve n B t - (curve n B s - d + W (t - s) ω) ≤ R} = T ∩ E := by
    ext ω
    exact and_comm
  rw [h3, ← h2]
  refine h1.trans ?_
  set K : ℝ := max C 0 * (1 + d) * (1 + R) * (1 + ((t : ℝ) - s)) ^ (-(3 : ℝ) / 2)
  have hK : 0 ≤ K := by
    have := le_max_right C 0
    positivity
  calc ∫⁻ r in Set.Ioi 0, ENNReal.ofReal
          (C * (1 + d) * (1 + r) * (1 + ((t : ℝ) - s)) ^ (-(3 : ℝ) / 2)) *
          (Set.Iic R).indicator 1 r
      ≤ ∫⁻ r in Set.Ioi 0, (Set.Iic R).indicator (fun _ => ENNReal.ofReal K) r := by
        refine setLIntegral_mono (measurable_const.indicator measurableSet_Iic) fun r hr => ?_
        by_cases h : r ∈ Set.Iic R
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Pi.one_apply, mul_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have hr0 : (0 : ℝ) < r := hr
          have hrR : r ≤ R := h
          refine mul_le_mul_of_nonneg_right ?_ h0
          refine mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
            (by linarith) (by linarith) (mul_nonneg (le_max_right _ _) (by linarith))
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    _ = ENNReal.ofReal K * volume (Set.Ioc 0 R) := by
        rw [lintegral_indicator_const measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
          Set.inter_comm, Set.Ioi_inter_Iic]
    _ = ENNReal.ofReal (max C 0 * (1 + d) * (1 + R) * R *
          (1 + ((t : ℝ) - s)) ^ (-(3 : ℝ) / 2)) := by
        rw [Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul hK]
        congr 1
        ring

/-- The terms of the sum over the size `j` of the unit interval. -/
private lemma W08_return_summable :
    Summable fun j : ℕ => ((j : ℝ) + 1) ^ 3 * Real.exp (-((j : ℝ) ^ 2 / 32)) := by
  have h := (summable_nat_add_iff 1).2
    (Real.summable_pow_mul_exp_neg_nat_mul 3 (show (0 : ℝ) < 1 / 32 by norm_num))
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    (h.mul_left (Real.exp (1 / 32)))
  have h1 : Real.exp (-((j : ℝ) ^ 2 / 32))
      ≤ Real.exp (1 / 32) * Real.exp (-(1 / 32) * ((j + 1 : ℕ) : ℝ)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h2 : (j : ℝ) ≤ (j : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero j
    push_cast
    linarith
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  push_cast
  ring

/-- Comparison on an interval may be tested at the rational times. -/
private lemma W08_return_rat {F : ℝ → ℝ} {lo hi : ℝ} (h : lo ≤ hi)
    (hF : ContinuousOn F (Set.Icc lo hi)) :
    (∀ s ∈ Set.Icc lo hi, F s ≤ 0) ↔ ∀ q : ℚ, F (max lo (min (q : ℝ) hi)) ≤ 0 := by
  have hcl : ∀ t : ℝ, max lo (min t hi) ∈ Set.Icc lo hi :=
    fun t => ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩
  refine ⟨fun H q => H _ (hcl _), fun H s hs => ?_⟩
  have hc : Continuous fun t => F (max lo (min t hi)) :=
    hF.comp_continuous (by fun_prop) hcl
  have := Rat.denseRange_cast.induction_on (p := fun t : ℝ => F (max lo (min t hi)) ≤ 0) s
    (isClosed_le hc continuous_const) H
  rwa [min_eq_left hs.2, max_eq_right hs.1] at this

private lemma W08_return_curve_cont (n B : ℝ) :
    ContinuousOn (curve n B) (Set.Icc 0 n) := by
  unfold curve
  refine continuousOn_const.add (continuousOn_const.mul (ContinuousOn.log (by fun_prop) ?_))
  intro s hs
  have : (0 : ℝ) ≤ min s (n - s) := le_min hs.1 (by linarith [hs.2])
  positivity

private lemma W08_return_cov {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {Z : ℝ≥0 → Ω → ℝ} (hZ : IsBrownianReal Z Q) (s t : ℝ≥0) :
    ∫ ω, Z s ω * Z t ω ∂Q = ((min s t : ℝ≥0) : ℝ) := by
  have h := hZ.toIsPreBrownianReal.covariance_eval s t
  unfold covariance at h
  simpa only [hZ.toIsPreBrownianReal.integral_eval, sub_zero] using h

/-- The bound of `eq:curve` holds for every Brownian motion with the constant of one. -/
private lemma W08_return_transfer {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {W : ℝ≥0 → Ω → ℝ} {F : ℝ≥0 → Ω' → ℝ} (hW : IsBrownianReal W P) (hF : IsBrownianReal F P')
    (hWm : ∀ t, Measurable (W t)) (hFm : ∀ t, Measurable (F t)) (y G R : ℝ) (c : ℝ≥0)
    (g : ℝ≥0 → ℝ) (hg : Continuous fun u => g (min u c)) :
    P' {ω | (∀ u ≤ c, y + F u ω ≤ g u) ∧ G - (y + F c ω) ≤ R} =
      P {ω | (∀ u ≤ c, y + W u ω ≤ g u) ∧ G - (y + W c ω) ≤ R} := by
  set Q : Set (ℝ≥0 → ℝ) := {p | (∀ q : ℚ, y + p (min (q : ℝ).toNNReal c)
      ≤ g (min (q : ℝ).toNNReal c)) ∧ G - (y + p c) ≤ R} with hQ
  have hQm : MeasurableSet Q := by
    have e : Q = (⋂ q : ℚ, {p : ℝ≥0 → ℝ | y + p (min (q : ℝ).toNNReal c)
        ≤ g (min (q : ℝ).toNNReal c)}) ∩ {p | G - (y + p c) ≤ R} := by
      ext p
      simp only [hQ, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [e]
    refine (MeasurableSet.iInter fun q => measurableSet_le ?_ measurable_const).inter
      (measurableSet_le ?_ measurable_const)
    · exact measurable_const.add (measurable_pi_apply _)
    · exact measurable_const.sub (measurable_const.add (measurable_pi_apply _))
  have key : ∀ p : ℝ≥0 → ℝ, Continuous p →
      (((∀ u ≤ c, y + p u ≤ g u) ∧ G - (y + p c) ≤ R) ↔ p ∈ Q) := by
    intro p hp
    refine and_congr ⟨fun H q => H _ (min_le_right _ _), fun H => ?_⟩ Iff.rfl
    exact W08_return_dense (continuous_const.add hp) hg H
  have hid : IdentDistrib (fun ω u => F u ω) (fun ω u => W u ω) P' P :=
    W08_return_identDistrib hF.isGaussianProcess hW.isGaussianProcess hFm hWm
      (fun u => hF.toIsPreBrownianReal.integral_eval u)
      (fun u => hW.toIsPreBrownianReal.integral_eval u)
      (fun s t => by rw [W08_return_cov hF, W08_return_cov hW])
  have eF : P' {ω | (∀ u ≤ c, y + F u ω ≤ g u) ∧ G - (y + F c ω) ≤ R}
      = P' ((fun ω u => F u ω) ⁻¹' Q) := by
    refine measure_congr ?_
    filter_upwards [hF.cont] with ω hω
    exact propext (key _ hω)
  have eW : P {ω | (∀ u ≤ c, y + W u ω ≤ g u) ∧ G - (y + W c ω) ≤ R}
      = P ((fun ω u => W u ω) ⁻¹' Q) := by
    refine measure_congr ?_
    filter_upwards [hW.cont] with ω hω
    exact propext (key _ hω)
  rw [eF, eW]
  exact hid.measure_mem_eq hQm

-- one long case distinction with many local definitions
set_option maxHeartbeats 1000000 in
/-- The probability of the event for one Brownian path. -/
private lemma W08_return_path (h1 : W03_curveDensity) {B L : ℝ} (hB : 1 ≤ B) (hL : 0 ≤ L) :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : ℝ≥0 → Ω → ℝ), IsBrownianReal W P → (∀ t, Measurable (W t)) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n b : ℝ) (k : ℕ), B < b → 1 ≤ k → (k : ℝ) ≤ n - 2 →
      P {ω | (∀ u : ℝ≥0, (u : ℝ) ≤ n → W u ω ≤ curve n B u) ∧ -L ≤ W n.toNNReal ω ∧
          ∃ u : ℝ≥0, (k : ℝ) ≤ u ∧ (u : ℝ) ≤ k + 1 ∧ b < W u ω} ≤
        ENNReal.ofReal (C * (1 + Real.log (1 + min (k : ℝ) (n - k))) ^ 3 /
          ((1 + (k : ℝ)) ^ ((3 : ℝ) / 2) * (1 + n - k) ^ ((3 : ℝ) / 2))) := by
  intro Ω _ P _ W hW hWm
  obtain ⟨C0, hC0⟩ := h1 Ω P W hW
  set C := max C0 0 with hC
  have hCnn : 0 ≤ C := le_max_right _ _
  set S : ℝ := ∑' j : ℕ, ((j : ℝ) + 1) ^ 3 * Real.exp (-((j : ℝ) ^ 2 / 32)) with hS
  have hSnn : 0 ≤ S := tsum_nonneg fun j => by positivity
  set K : ℝ := C * (1 + B) * (B + 6) ^ 2 * (C * (2 * (B + 7)) * (1 + (B + L)) * (B + L)) * 4 *
    (2 : ℝ) ^ ((3 : ℝ) / 2) with hK
  have hB0 : 0 ≤ B := by linarith
  have hKnn : 0 ≤ K := by positivity
  refine ⟨K * S, mul_nonneg hKnn hSnn, fun n b k hb hk hkn => ?_⟩
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn0 : 0 ≤ n := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set κ : ℝ≥0 := (k : ℝ≥0) with hκ
  set τ : ℝ≥0 := n.toNNReal with hτ
  have hτn : (τ : ℝ) = n := Real.coe_toNNReal n hn0
  have hκk : (κ : ℝ) = k := by simp [hκ]
  have hκ1 : ((κ + 1 : ℝ≥0) : ℝ) = k + 1 := by simp [hκ]
  have hκτ : κ + 1 ≤ τ := by
    rw [← NNReal.coe_le_coe, hκ1, hτn]
    linarith
  set c : ℝ≥0 := τ - (κ + 1) with hc
  have hcn : (c : ℝ) = n - (k + 1) := by rw [hc, NNReal.coe_sub hκτ, hτn, hκ1]
  set m : ℝ := min (k : ℝ) (n - k) with hm
  have hm1 : 1 ≤ m := le_min hk1 (by linarith)
  set Lg : ℝ := 1 + Real.log (1 + m) with hLg
  have hlog : 0 ≤ Real.log (1 + m) := Real.log_nonneg (by linarith)
  have hLg1 : 1 ≤ Lg := by linarith
  have hgk : curve n B k = B + 4 * Real.log (1 + m) := rfl
  have hk1n : (0 : ℝ) ≤ min ((k : ℝ) + 1) (n - (k + 1)) := le_min (by linarith) (by linarith)
  have hlog1 : 0 ≤ Real.log (1 + min ((k : ℝ) + 1) (n - (k + 1))) :=
    Real.log_nonneg (by linarith)
  have hgk1 : curve n B (k + 1) ≤ B + 4 * Lg := by
    have h3 : min ((k : ℝ) + 1) (n - (k + 1)) ≤ m + 1 := by
      rw [hm, ← min_add_add_right]
      exact min_le_min le_rfl (by linarith)
    have h4 : Real.log (1 + min ((k : ℝ) + 1) (n - (k + 1))) ≤ Real.log 2 + Real.log (1 + m) := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log (by linarith) (by linarith)
    have h5 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    unfold curve
    linarith
  have hgk0 : 0 ≤ curve n B k := by rw [hgk]; linarith
  have hgk10 : 0 ≤ curve n B (k + 1) := by unfold curve; linarith
  have hg0 : curve n B 0 = B := by
    unfold curve
    rw [sub_zero, min_eq_left hn0, add_zero, Real.log_one, mul_zero, add_zero]
  have hgn : curve n B n = B := by
    unfold curve
    rw [sub_self, min_eq_right hn0, add_zero, Real.log_one, mul_zero, add_zero]
  -- continuity of the curve along the past and the future
  have hcurve : ∀ (s d : ℝ≥0), (s : ℝ) + d ≤ n →
      Continuous fun u : ℝ≥0 => curve n B ((s : ℝ) + (min u d : ℝ≥0)) := by
    intro s d hsd
    refine (W08_return_curve_cont n B).comp_continuous (by fun_prop) fun u => ⟨by positivity, ?_⟩
    have : ((min u d : ℝ≥0) : ℝ) ≤ d := by exact_mod_cast min_le_right u d
    linarith
  -- the increments on the unit interval and after it
  set V : ℝ≥0 → Ω → ℝ := fun u ω => W (κ + u) ω - W κ ω with hV
  set F : ℝ≥0 → Ω → ℝ := fun u ω => W (κ + 1 + u) ω - W (κ + 1) ω with hF
  have hVB : IsBrownianReal V P := hW.shift κ
  have hFB : IsBrownianReal F P := hW.shift (κ + 1)
  have hVm : ∀ u, Measurable (V u) := fun u => (hWm _).sub (hWm _)
  have hFm : ∀ u, Measurable (F u) := fun u => (hWm _).sub (hWm _)
  -- the sets of paths
  set A : ℕ → Set (ℝ≥0 → ℝ) := fun j => {x |
    (∀ q : ℚ, x (min (q : ℝ).toNNReal κ) ≤ curve n B (min (q : ℝ).toNNReal κ : ℝ≥0)) ∧
    -((j : ℝ) + 1) ≤ x κ ∧ x (κ + 1) ∈ Set.Icc (-(2 * ((j : ℝ) + 1))) (curve n B (k + 1)) ∧
    (j = 0 ∨ ∃ q : ℚ, (j : ℝ) < |x (κ + min (q : ℝ).toNNReal 1) - x κ|)} with hA
  set Sj : ℕ → Set ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) := fun j => {z | z.1 ∈ A j ∧
    (∀ q : ℚ, z.1 (κ + 1) + z.2 (min (q : ℝ).toNNReal c)
      ≤ curve n B ((κ + 1 : ℝ≥0) + (min (q : ℝ).toNNReal c : ℝ≥0))) ∧
    curve n B τ - (z.1 (κ + 1) + z.2 c) ≤ B + L} with hSj
  have hAm : ∀ j, MeasurableSet (A j) := by
    intro j
    have e : A j = (⋂ q : ℚ, {x : ℝ≥0 → ℝ | x (min (q : ℝ).toNNReal κ)
          ≤ curve n B (min (q : ℝ).toNNReal κ : ℝ≥0)}) ∩
        ({x | -((j : ℝ) + 1) ≤ x κ} ∩
        ((fun x : ℝ≥0 → ℝ => x (κ + 1)) ⁻¹' Set.Icc (-(2 * ((j : ℝ) + 1))) (curve n B (k + 1)) ∩
        ({_x | j = 0} ∪ ⋃ q : ℚ, {x : ℝ≥0 → ℝ |
          (j : ℝ) < |x (κ + min (q : ℝ).toNNReal 1) - x κ|}))) := by
      ext x
      simp only [hA, Set.mem_inter_iff, Set.mem_union, Set.mem_iInter, Set.mem_iUnion,
        Set.mem_preimage, Set.mem_ofPred_eq]
    rw [e]
    refine (MeasurableSet.iInter fun q =>
      measurableSet_le (measurable_pi_apply _) measurable_const).inter
      ((measurableSet_le measurable_const (measurable_pi_apply _)).inter
      ((measurableSet_Icc.preimage (measurable_pi_apply _)).inter
      ((MeasurableSet.const _).union (MeasurableSet.iUnion fun q => ?_))))
    exact measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((measurable_pi_apply (κ + min (q : ℝ).toNNReal 1)).sub
        (measurable_pi_apply κ)))
  have hSm : ∀ j, MeasurableSet (Sj j) := by
    intro j
    have e : Sj j = Prod.fst ⁻¹' A j ∩
        ((⋂ q : ℚ, {z : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) | z.1 (κ + 1) + z.2 (min (q : ℝ).toNNReal c)
          ≤ curve n B ((κ + 1 : ℝ≥0) + (min (q : ℝ).toNNReal c : ℝ≥0))}) ∩
        {z | curve n B τ - (z.1 (κ + 1) + z.2 c) ≤ B + L}) := by
      ext z
      simp only [hSj, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
    have h1' : ∀ u : ℝ≥0, Measurable fun z : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) => z.1 u :=
      fun u => (measurable_pi_apply u).comp measurable_fst
    have h2' : ∀ u : ℝ≥0, Measurable fun z : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) => z.2 u :=
      fun u => (measurable_pi_apply u).comp measurable_snd
    rw [e]
    refine ((hAm j).preimage measurable_fst).inter ((MeasurableSet.iInter fun q =>
      measurableSet_le ((h1' _).add (h2' _)) measurable_const).inter
      (measurableSet_le (measurable_const.sub ((h1' _).add (h2' _))) measurable_const))
  set X : Ω → ℝ≥0 → ℝ := fun ω u => W (min u (κ + 1)) ω with hX
  set Y : Ω → ℝ≥0 → ℝ := fun ω u => F u ω with hY
  have hXm : Measurable X := Measurable.of_eval fun u => hWm _
  have hYm : Measurable Y := Measurable.of_eval hFm
  have hXY : IndepFun X Y P := by
    have h := hW.toIsPreBrownianReal.indepFun_shift (κ + 1)
    have hφ : Measurable fun (z : Set.Iic (κ + 1) → ℝ) (u : ℝ≥0) =>
        z ⟨min u (κ + 1), Set.mem_Iic.2 (min_le_right _ _)⟩ :=
      Measurable.of_eval fun u =>
        measurable_pi_apply
          (⟨min u (κ + 1), Set.mem_Iic.2 (min_le_right u (κ + 1))⟩ : Set.Iic (κ + 1))
    exact (h.comp measurable_id hφ).symm
  -- independence of the past and of the unit interval
  set Z : Ω → Set.Iic κ → ℝ := fun ω t => W t ω with hZ
  set U : Ω → ℝ≥0 → ℝ := fun ω u => V u ω with hU
  have hUZ : IndepFun U Z P := hW.toIsPreBrownianReal.indepFun_shift κ
  -- the decomposition
  have hsub : ∀ᵐ ω ∂P, (∀ u : ℝ≥0, (u : ℝ) ≤ n → W u ω ≤ curve n B u) → -L ≤ W τ ω →
      (∃ u : ℝ≥0, (k : ℝ) ≤ u ∧ (u : ℝ) ≤ k + 1 ∧ b < W u ω) →
      ∃ j, (X ω, Y ω) ∈ Sj j := by
    filter_upwards [hW.cont] with ω hω hbelow hend hex
    obtain ⟨u, hku, hu1, hbu⟩ := hex
    have hVc : Continuous fun s => V s ω := (hω.comp (continuous_const.add continuous_id)).sub
      continuous_const
    have hbdd : ∃ j : ℕ, ∀ s ≤ (1 : ℝ≥0), |V s ω| ≤ (j : ℝ) + 1 := by
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := 1)).exists_bound_of_continuousOn
        hVc.continuousOn
      obtain ⟨j, hj⟩ := exists_nat_ge M
      refine ⟨j, fun s hs => ?_⟩
      have := hM s ⟨zero_le, hs⟩
      rw [Real.norm_eq_abs] at this
      linarith
    classical
    set j := Nat.find hbdd with hj
    have hjb : ∀ s ≤ (1 : ℝ≥0), |V s ω| ≤ (j : ℝ) + 1 := Nat.find_spec hbdd
    refine ⟨j, ?_⟩
    have hκu : κ ≤ u := by
      rw [← NNReal.coe_le_coe, hκk]
      exact hku
    have hs1 : u - κ ≤ 1 := by
      rw [tsub_le_iff_left, ← NNReal.coe_le_coe, hκ1]
      exact hu1
    have hVu : V (u - κ) ω = W u ω - W κ ω := by
      simp only [hV, add_tsub_cancel_of_le hκu]
    have hWκ : -((j : ℝ) + 1) ≤ W κ ω := by
      have h := (abs_le.1 (hjb _ hs1)).2
      rw [hVu] at h
      linarith
    have hV1 : V 1 ω = W (κ + 1) ω - W κ ω := rfl
    have hWκ1 : -(2 * ((j : ℝ) + 1)) ≤ W (κ + 1) ω := by
      have h := (abs_le.1 (hjb 1 le_rfl)).1
      rw [hV1] at h
      linarith
    have hWκ1' : W (κ + 1) ω ≤ curve n B (k + 1) := by
      have h := hbelow (κ + 1) (by rw [hκ1]; linarith)
      rwa [hκ1] at h
    have hXκ : X ω κ = W κ ω := by
      simp only [hX, min_eq_left (show κ ≤ κ + 1 from le_self_add)]
    have hXκ1 : X ω (κ + 1) = W (κ + 1) ω := by simp only [hX, min_self]
    refine ⟨⟨fun q => ?_, ?_, ?_, ?_⟩, fun q => ?_, ?_⟩
    · have hle : min (q : ℝ).toNNReal κ ≤ κ := min_le_right _ _
      have e : X ω (min (q : ℝ).toNNReal κ) = W (min (q : ℝ).toNNReal κ) ω := by
        simp only [hX, min_eq_left (hle.trans le_self_add)]
      show X ω _ ≤ _
      rw [e]
      refine hbelow _ ?_
      have : ((min (q : ℝ).toNNReal κ : ℝ≥0) : ℝ) ≤ κ := by exact_mod_cast hle
      rw [hκk] at this
      linarith
    · show _ ≤ X ω κ
      rw [hXκ]
      exact hWκ
    · show X ω (κ + 1) ∈ _
      rw [hXκ1]
      exact ⟨hWκ1, hWκ1'⟩
    · rcases Nat.eq_zero_or_pos j with h0 | hpos
      · exact Or.inl h0
      refine Or.inr ?_
      dsimp only
      have hnot := Nat.find_min hbdd (show j - 1 < j by omega)
      have hcast : ((j - 1 : ℕ) : ℝ) + 1 = j := by
        exact_mod_cast Nat.sub_add_cancel hpos
      rw [hcast] at hnot
      by_contra hcon
      apply hnot
      have hall : ∀ q : ℚ, |V (min (q : ℝ).toNNReal 1) ω| ≤ (j : ℝ) := by
        intro q
        by_contra hlt
        refine hcon ⟨q, ?_⟩
        have hle : κ + min (q : ℝ).toNNReal 1 ≤ κ + 1 :=
          add_le_add le_rfl (min_le_right _ _)
        have e : X ω (κ + min (q : ℝ).toNNReal 1) = W (κ + min (q : ℝ).toNNReal 1) ω := by
          simp only [hX, min_eq_left hle]
        rw [e, hXκ]
        exact not_le.1 hlt
      exact W08_return_dense (g := fun _ => (j : ℝ)) (c := 1) (continuous_abs.comp hVc)
        continuous_const hall
    · have hle : min (q : ℝ).toNNReal c ≤ c := min_le_right _ _
      show X ω (κ + 1) + F (min (q : ℝ).toNNReal c) ω ≤ _
      rw [hXκ1]
      simp only [hF, add_sub_cancel]
      rw [← NNReal.coe_add]
      refine hbelow _ ?_
      have : ((min (q : ℝ).toNNReal c : ℝ≥0) : ℝ) ≤ c := by exact_mod_cast hle
      rw [NNReal.coe_add, hκ1]
      rw [hcn] at this
      linarith
    · show curve n B τ - (X ω (κ + 1) + F c ω) ≤ B + L
      rw [hXκ1]
      simp only [hF, add_sub_cancel, hc, add_tsub_cancel_of_le hκτ, hτn, hgn]
      linarith
  -- the bound for one `j`
  have hterm : ∀ j : ℕ, P {ω | (X ω, Y ω) ∈ Sj j} ≤
      ENNReal.ofReal (K * Lg ^ 3 / ((1 + (k : ℝ)) ^ ((3 : ℝ) / 2) *
        (1 + n - k) ^ ((3 : ℝ) / 2)) *
        (((j : ℝ) + 1) ^ 3 * Real.exp (-((j : ℝ) ^ 2 / 32)))) := by
    intro j
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    set T : ℝ := ((j : ℝ) + 1) * Lg with hT
    have hT1 : 1 ≤ T := by
      have := mul_le_mul (show (1 : ℝ) ≤ (j : ℝ) + 1 by linarith) hLg1 zero_le_one (by linarith)
      simpa using this
    set RE : ℝ := curve n B k + ((j : ℝ) + 1) with hRE
    have hRE0 : 0 ≤ RE := by linarith
    have hTj : (j : ℝ) + 1 ≤ T := le_mul_of_one_le_right (by linarith) hLg1
    have hTL : Lg ≤ T := le_mul_of_one_le_left (by linarith) (by linarith)
    have hBT : B ≤ B * T := le_mul_of_one_le_right hB0 hT1
    have hRET : RE ≤ (B + 5) * T := by
      have : RE = B + 4 * Lg - 4 + ((j : ℝ) + 1) := by rw [hRE, hgk, hLg]; ring
      linarith
    set DF : ℝ := curve n B (k + 1) + 2 * ((j : ℝ) + 1) with hDF
    have hDF0 : 0 ≤ DF := by linarith
    have hDFT : 1 + DF ≤ 2 * (B + 7) * T := by
      have : 1 + DF ≤ (B + 7) * T := by linarith
      nlinarith
    set Φ : ℝ := C * (1 + DF) * (1 + (B + L)) * (B + L) * (n - k) ^ (-(3 : ℝ) / 2) with hΦ
    have hnk : (0 : ℝ) < n - k := by linarith
    have hfut : ∀ a ∈ A j, P {ω | (a, Y ω) ∈ Sj j} ≤ ENNReal.ofReal Φ := by
      intro a ha
      set y : ℝ := a (κ + 1) with hy
      have hyI : y ∈ Set.Icc (-(2 * ((j : ℝ) + 1))) (curve n B (k + 1)) := ha.2.2.1
      set g : ℝ≥0 → ℝ := fun u => curve n B ((κ + 1 : ℝ≥0) + u) with hg
      have hgc : Continuous fun u => g (min u c) := by
        refine hcurve (κ + 1) c ?_
        rw [hκ1, hcn]
        linarith
      have e1 : P {ω | (a, Y ω) ∈ Sj j} ≤
          P {ω | (∀ u ≤ c, y + F u ω ≤ g u) ∧ curve n B τ - (y + F c ω) ≤ B + L} := by
        refine measure_mono_ae ?_
        filter_upwards [hFB.cont] with ω hω hmem
        exact ⟨W08_return_dense (continuous_const.add hω) hgc hmem.2.1, hmem.2.2⟩
      have e2 := W08_return_transfer hW hFB hWm hFm y (curve n B τ) (B + L) c g hgc
      have hst : ((κ + 1 : ℝ≥0) : ℝ) + 1 ≤ τ := by rw [hκ1, hτn]; linarith
      have e3 := W08_return_gap (P := P) hWm hC0 n B (curve n B (k + 1) - y) (B + L) (κ + 1) τ
        hst hτn.le (by linarith [hyI.2]) (by linarith)
      have he : curve n B ((κ + 1 : ℝ≥0) : ℝ) - (curve n B (k + 1) - y) = y := by
        rw [hκ1]
        ring
      simp only [he] at e3
      refine e1.trans (e2.le.trans (e3.trans (ENNReal.ofReal_le_ofReal ?_)))
      have hpow : (1 + ((τ : ℝ) - (κ + 1 : ℝ≥0))) = n - k := by rw [hτn, hκ1]; ring
      rw [hpow, hΦ, ← hC]
      have : 1 + (curve n B (k + 1) - y) ≤ 1 + DF := by linarith [hyI.1]
      have h0 : (0 : ℝ) ≤ (n - k) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg hnk.le _
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hCnn) (by linarith))
        (by linarith)) h0
    have hind := W08_return_indep hXY hXm hYm (hSm j) (ENNReal.ofReal Φ) (hAm j)
      (fun a b h => h.1) hfut
    -- the past and the unit interval
    set E1 : Set (Set.Iic κ → ℝ) := {z |
      (∀ q : ℚ, z ⟨min (q : ℝ).toNNReal κ, Set.mem_Iic.2 (min_le_right _ _)⟩
        ≤ curve n B (min (q : ℝ).toNNReal κ : ℝ≥0)) ∧
      -((j : ℝ) + 1) ≤ z ⟨κ, Set.mem_Iic.2 le_rfl⟩} with hE1
    set D1 : Set (ℝ≥0 → ℝ) := {v | j = 0 ∨ ∃ q : ℚ,
      (j : ℝ) < |v (min (q : ℝ).toNNReal 1) - v 0|} with hD1
    have hE1m : MeasurableSet E1 := by
      have e : E1 = (⋂ q : ℚ, {z : Set.Iic κ → ℝ |
            z ⟨min (q : ℝ).toNNReal κ, Set.mem_Iic.2 (min_le_right _ _)⟩
            ≤ curve n B (min (q : ℝ).toNNReal κ : ℝ≥0)}) ∩
          {z | -((j : ℝ) + 1) ≤ z ⟨κ, Set.mem_Iic.2 le_rfl⟩} := by
        ext z
        simp only [hE1, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      rw [e]
      exact (MeasurableSet.iInter fun q =>
        measurableSet_le (measurable_pi_apply _) measurable_const).inter
        (measurableSet_le measurable_const (measurable_pi_apply _))
    have hD1m : MeasurableSet D1 := by
      have e : D1 = {_v | j = 0} ∪ ⋃ q : ℚ, {v : ℝ≥0 → ℝ |
          (j : ℝ) < |v (min (q : ℝ).toNNReal 1) - v 0|} := by
        ext v
        simp only [hD1, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
      rw [e]
      exact (MeasurableSet.const _).union (MeasurableSet.iUnion fun q =>
        measurableSet_lt measurable_const
          (continuous_abs.measurable.comp ((measurable_pi_apply (min (q : ℝ).toNNReal 1)).sub
            (measurable_pi_apply 0))))
    have hsplit : P {ω | X ω ∈ A j} ≤ P (U ⁻¹' D1) * P (Z ⁻¹' E1) := by
      rw [← hUZ.measure_inter_preimage_eq_mul _ _ hD1m hE1m]
      refine measure_mono fun ω hω => ?_
      obtain ⟨hp, hlow, -, hbig⟩ := hω
      have hXle : ∀ u ≤ κ + 1, X ω u = W u ω := fun u hu => by
        simp only [hX, min_eq_left hu]
      have hκle : κ ≤ κ + 1 := le_self_add
      refine ⟨?_, fun q => ?_, ?_⟩
      · rcases hbig with h0 | ⟨q, hq⟩
        · exact Or.inl h0
        refine Or.inr ⟨q, ?_⟩
        rw [hXle _ (add_le_add le_rfl (min_le_right _ _)), hXle _ hκle] at hq
        have e : U ω (min (q : ℝ).toNNReal 1) - U ω 0
            = W (κ + min (q : ℝ).toNNReal 1) ω - W κ ω := by
          simp only [hU, hV, add_zero, sub_self, sub_zero]
        rw [e]
        exact hq
      · have h := hp q
        rw [hXle _ ((min_le_right _ _).trans hκle)] at h
        exact h
      · rw [hXle _ hκle] at hlow
        exact hlow
    have hD : P (U ⁻¹' D1) ≤ ENNReal.ofReal (4 * Real.exp (-((j : ℝ) ^ 2 / 32))) := by
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · refine prob_le_one.trans ?_
        rw [h0]
        norm_num
      have hj' : (0 : ℝ) < j := by exact_mod_cast hpos
      have h := LatticeProb.measure_exists_abs_sub_ge_le hVB hVm 1 hj'
      rw [NNReal.coe_one, mul_one] at h
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      refine le_trans (measure_mono fun ω hω => ?_) h
      rcases hω with h0 | ⟨q, hq⟩
      · exact absurd h0 hpos.ne'
      exact ⟨_, min_le_right _ _, hq.le⟩
    set Ψ : ℝ := C * (1 + B) * (1 + RE) * RE * (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2) with hΨ
    have hE : P (Z ⁻¹' E1) ≤ ENNReal.ofReal Ψ := by
      have hst : ((0 : ℝ≥0) : ℝ) + 1 ≤ κ := by rw [NNReal.coe_zero, hκk]; linarith
      have e3 := W08_return_gap (P := P) hWm hC0 n B B RE 0 κ hst (by rw [hκk]; linarith)
        hB0 hRE0
      have he : curve n B ((0 : ℝ≥0) : ℝ) - B = 0 := by
        rw [NNReal.coe_zero, hg0, sub_self]
      simp only [he] at e3
      simp only [NNReal.coe_zero, zero_add, tsub_zero] at e3
      refine le_trans (measure_mono_ae ?_) (e3.trans (le_of_eq ?_))
      · filter_upwards [hW.cont] with ω hω hmem
        obtain ⟨hp, hlow⟩ := hmem
        refine ⟨?_, ?_⟩
        · refine W08_return_dense (g := fun u => curve n B (u : ℝ)) hω ?_ hp
          have h := hcurve 0 κ (by rw [NNReal.coe_zero, zero_add, hκk]; linarith)
          simpa only [NNReal.coe_zero, zero_add] using h
        · have hlow' : -((j : ℝ) + 1) ≤ W κ ω := hlow
          rw [hκk, hRE]
          linarith
      · rw [hΨ, hκk]
    have hΨ0 : 0 ≤ Ψ := by
      have : (0 : ℝ) ≤ (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
      positivity
    have hΦ0 : 0 ≤ Φ := by
      have : (0 : ℝ) ≤ (n - k) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg hnk.le _
      positivity
    refine hind.trans ((mul_le_mul_right (hsplit.trans (mul_le_mul' hD hE)) _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hΦ0]
    refine ENNReal.ofReal_le_ofReal ?_
    -- the numbers
    have hfar : (n - k) ^ (-(3 : ℝ) / 2)
        ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) * (1 + n - k) ^ (-(3 : ℝ) / 2) := by
      have h := Real.rpow_le_rpow_of_nonpos (show (0 : ℝ) < 1 + n - k by linarith)
        (show 1 + n - k ≤ 2 * (n - k) by linarith) (show (-(3 : ℝ) / 2) ≤ 0 by norm_num)
      rw [Real.mul_rpow (by norm_num) hnk.le] at h
      have h2 : (2 : ℝ) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ (-(3 : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add (by norm_num)]
        norm_num
      have h3 := mul_le_mul_of_nonneg_left h
        (show (0 : ℝ) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) by positivity)
      rwa [← mul_assoc, h2, one_mul] at h3
    have hinv : ∀ x : ℝ, 0 ≤ x → x ^ (-(3 : ℝ) / 2) = (x ^ ((3 : ℝ) / 2))⁻¹ := by
      intro x hx
      rw [neg_div, Real.rpow_neg hx]
    set p : ℝ := (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2) with hp
    set r : ℝ := (1 + n - k) ^ (-(3 : ℝ) / 2) with hr
    have hp0 : 0 ≤ p := Real.rpow_nonneg (by linarith) _
    have hr0 : 0 ≤ r := Real.rpow_nonneg (by linarith) _
    have hrhs : K * Lg ^ 3 / ((1 + (k : ℝ)) ^ ((3 : ℝ) / 2) * (1 + n - k) ^ ((3 : ℝ) / 2))
        = K * Lg ^ 3 * p * r := by
      rw [hp, hr, hinv _ (by linarith), hinv _ (by linarith), div_eq_mul_inv, mul_inv,
        ← mul_assoc]
    rw [hrhs]
    set e : ℝ := Real.exp (-((j : ℝ) ^ 2 / 32)) with he
    have he0 : 0 ≤ e := (Real.exp_pos _).le
    have hΨle : Ψ ≤ C * (1 + B) * ((B + 6) ^ 2 * T ^ 2) * p := by
      have h1' : (1 + RE) * RE ≤ (B + 6) ^ 2 * T ^ 2 := by
        have a1 : 1 + RE ≤ (B + 6) * T := by linarith
        have a2 : RE ≤ (B + 6) * T := by linarith
        have := mul_le_mul a1 a2 hRE0 (by positivity)
        linarith [show (B + 6) * T * ((B + 6) * T) = (B + 6) ^ 2 * T ^ 2 by ring]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1'
        (show 0 ≤ C * (1 + B) by positivity)) hp0
      refine le_trans (le_of_eq ?_) this
      rw [hΨ]
      ring
    have hΦle : Φ ≤ C * (2 * (B + 7) * T) * (1 + (B + L)) * (B + L)
        * ((2 : ℝ) ^ ((3 : ℝ) / 2) * r) := by
      rw [hΦ]
      refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hDFT hCnn) (by linarith)) (by linarith)) hfar
        (Real.rpow_nonneg hnk.le _) (by positivity)
    have h := mul_le_mul hΦle (mul_le_mul_of_nonneg_left hΨle (show 0 ≤ 4 * e by positivity))
      (mul_nonneg (by positivity) hΨ0) (by positivity)
    refine h.trans (le_of_eq ?_)
    rw [hK, hT]
    ring
  -- the sum over `j`
  have hsum := W08_return_summable.mul_left (K * Lg ^ 3 / ((1 + (k : ℝ)) ^ ((3 : ℝ) / 2) *
    (1 + n - k) ^ ((3 : ℝ) / 2)))
  have hfac : 0 ≤ K * Lg ^ 3 / ((1 + (k : ℝ)) ^ ((3 : ℝ) / 2) * (1 + n - k) ^ ((3 : ℝ) / 2)) := by
    have h2 : (0 : ℝ) ≤ (1 + (k : ℝ)) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
    have h3 : (0 : ℝ) ≤ (1 + n - k) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
    positivity
  calc P {ω | (∀ u : ℝ≥0, (u : ℝ) ≤ n → W u ω ≤ curve n B u) ∧ -L ≤ W τ ω ∧
          ∃ u : ℝ≥0, (k : ℝ) ≤ u ∧ (u : ℝ) ≤ k + 1 ∧ b < W u ω}
      ≤ P (⋃ j, {ω | (X ω, Y ω) ∈ Sj j}) := by
        refine measure_mono_ae ?_
        filter_upwards [hsub] with ω h hmem
        exact Set.mem_iUnion.2 (h hmem.1 hmem.2.1 hmem.2.2)
    _ ≤ ∑' j, P {ω | (X ω, Y ω) ∈ Sj j} := measure_iUnion_le _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (K * Lg ^ 3 / ((1 + (k : ℝ)) ^ ((3 : ℝ) / 2) *
          (1 + n - k) ^ ((3 : ℝ) / 2)) *
          (((j : ℝ) + 1) ^ 3 * Real.exp (-((j : ℝ) ^ 2 / 32)))) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (K * S * Lg ^ 3 / ((1 + (k : ℝ)) ^ ((3 : ℝ) / 2) *
          (1 + n - k) ^ ((3 : ℝ) / 2))) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg hfac (by positivity)) hsum,
          tsum_mul_left, ← hS]
        congr 1
        ring

/-- W08: eq:return and the place where the curve exceeds `b`. -/
theorem W08_return_holds (h1 : W03_curveDensity) (h2 : P08_tilt) (h3 : P02_brownian) :
    W08_return := by
  intro χ hχ B L hB hL
  refine ⟨?_, ?_⟩
  swap
  · intro n b hb s hs hbs
    have h0 : (0 : ℝ) ≤ min s (n - s) := le_min hs.1 (by linarith [hs.2])
    have h4 : (b - B) / 4 < Real.log (1 + min s (n - s)) := by
      unfold curve at hbs
      linarith
    have h5 := (Real.lt_log_iff_exp_lt (by linarith)).1 h4
    linarith
  obtain ⟨Ω', _, P', W, hWm, hW⟩ := LatticeProb.exists_isBrownianReal
  have : IsProbabilityMeasure P' := hW.isGaussianProcess.isProbabilityMeasure
  obtain ⟨C, -, hC⟩ := W08_return_path h1 hB hL Ω' P' W hW hWm
  refine ⟨C, 3, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
  intro Ω _ P _ h Fl hI x b hb k hk hkn
  dsimp only
  set n : ℝ := Vsc χ N with hn
  set a : ℝ := slope n with ha
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn0 : 0 ≤ n := by linarith
  have hkk : (k : ℝ) ≤ k + 1 := by linarith
  set cl : ℝ → ℝ := fun t => max 0 (min t n) with hcl
  set ck : ℝ → ℝ := fun t => max (k : ℝ) (min t (k + 1)) with hck
  have hclI : ∀ t, cl t ∈ Set.Icc 0 n :=
    fun t => ⟨le_max_left _ _, max_le hn0 (min_le_right _ _)⟩
  have hckI : ∀ t, ck t ∈ Set.Icc (k : ℝ) (k + 1) :=
    fun t => ⟨le_max_left _ _, max_le hkk (min_le_right _ _)⟩
  have hsubI : Set.Icc (k : ℝ) (k + 1) ⊆ Set.Icc 0 n :=
    fun s hs => ⟨hk0.trans hs.1, by linarith [hs.2]⟩
  have hclid : ∀ t ∈ Set.Icc 0 n, cl t = t := fun t ht => by
    simp only [hcl, min_eq_left ht.2, max_eq_right ht.1]
  set G : ℝ → Set (ℝ → ℝ) := fun d => {y |
    (∀ q : ℚ, y (cl q) - d * cl q ≤ curve n B (cl q)) ∧ -L ≤ y n - d * n ∧
    ∃ q : ℚ, b < y (ck q) - d * ck q} with hG
  have hGm : ∀ d, MeasurableSet (G d) := by
    intro d
    have e : G d = (⋂ q : ℚ, {y : ℝ → ℝ | y (cl q) - d * cl q ≤ curve n B (cl q)}) ∩
        ({y | -L ≤ y n - d * n} ∩ ⋃ q : ℚ, {y : ℝ → ℝ | b < y (ck q) - d * ck q}) := by
      ext y
      simp only [hG, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
    rw [e]
    exact (MeasurableSet.iInter fun q => measurableSet_le
      ((measurable_pi_apply _).sub measurable_const) measurable_const).inter
      ((measurableSet_le measurable_const
        ((measurable_pi_apply _).sub measurable_const)).inter
      (MeasurableSet.iUnion fun q => measurableSet_lt measurable_const
        ((measurable_pi_apply _).sub measurable_const)))
  set Yx : Ω → ℝ → ℝ := fun ω s => h s x ω with hYx
  have hYxm : Measurable Yx := Measurable.of_eval fun s => hI.measurable_h s x
  have hset : {ω | (∀ s ∈ Set.Icc 0 n, h s x ω - a * s ≤ curve n B s) ∧ -L ≤ h n x ω - a * n ∧
      ∃ s ∈ Set.Icc (k : ℝ) (k + 1), b < h s x ω - a * s} = Yx ⁻¹' G a := by
    ext ω
    have hc := hI.continuous x ω
    refine and_congr ?_ (and_congr Iff.rfl ?_)
    · have hF : ContinuousOn (fun s => h s x ω - a * s - curve n B s) (Set.Icc 0 n) :=
        (hc.sub (continuous_const.mul continuous_id)).continuousOn.sub
          (W08_return_curve_cont n B)
      have := W08_return_rat hn0 hF
      simp only [sub_nonpos] at this
      exact this
    · have hF : ContinuousOn (fun s => h s x ω - a * s - b) (Set.Icc (k : ℝ) (k + 1)) :=
        ((hc.sub (continuous_const.mul continuous_id)).sub continuous_const).continuousOn
      have := not_congr (W08_return_rat hkk hF)
      simp only [sub_nonpos, not_forall, not_le, exists_prop] at this
      exact this
  -- the tilt at time `n`
  have hnI : n ∈ Set.Icc 0 n := ⟨hn0, le_rfl⟩
  have hgauss : IsGaussianProcess (fun s ω => h s x ω) P :=
    hI.gaussian.comp_right (fun s : ℝ => (Sum.inl (s, x) : (ℝ × Z4) ⊕ Z4))
  have hcov : ∀ t ∈ Set.Icc 0 n, ∫ ω, h t x ω * h n x ω ∂P = t := by
    intro t ht
    rw [hI.cov_h t ht n hnI, h3 χ hχ N hN x t ht n hnI, min_eq_left ht.2]
  have hvar : variance (fun ω => h n x ω) P = n := by
    rw [variance_of_integral_eq_zero (hI.measurable_h n x).aemeasurable (hI.centred_h n x)]
    simp only [sq]
    exact hcov n hnI
  have hcv : ∀ t ∈ Set.Icc 0 n, covariance (fun ω => h t x ω) (fun ω => h n x ω) P = t := by
    intro t ht
    unfold covariance
    simp only [hI.centred_h, sub_zero]
    exact hcov t ht
  have htilt := h2 Ω P ℝ (fun s ω => h s x ω) hgauss (fun s => hI.measurable_h s x)
    (fun s => hI.centred_h s x) n a ((G a).indicator 1) (measurable_one.indicator (hGm a))
  rw [hvar] at htilt
  have hshift : ∀ ω, ((fun s => h s x ω + a * covariance (fun ω => h s x ω)
      (fun ω => h n x ω) P) ∈ G a ↔ Yx ω ∈ G 0) := by
    intro ω
    have e1 : ∀ q : ℚ, covariance (fun ω => h (cl q) x ω) (fun ω => h n x ω) P = cl q :=
      fun q => hcv _ (hclI _)
    have e2 : ∀ q : ℚ, covariance (fun ω => h (ck q) x ω) (fun ω => h n x ω) P = ck q :=
      fun q => hcv _ (hsubI (hckI _))
    simp only [hG, Set.mem_ofPred_eq, e1, e2, hcv n hnI, add_sub_cancel_right, zero_mul,
      sub_zero, hYx]
  have hlhs : ∫⁻ ω in {ω | (∀ s ∈ Set.Icc 0 n, h s x ω - a * s ≤ curve n B s) ∧
        -L ≤ h n x ω - a * n ∧ ∃ s ∈ Set.Icc (k : ℝ) (k + 1), b < h s x ω - a * s},
        ENNReal.ofReal (Real.exp (a * h n x ω - a ^ 2 * n / 2)) ∂P = P (Yx ⁻¹' G 0) := by
    rw [hset, ← lintegral_indicator ((hGm a).preimage hYxm)]
    have e : ∀ ω, (Yx ⁻¹' G a).indicator
        (fun ω => ENNReal.ofReal (Real.exp (a * h n x ω - a ^ 2 * n / 2))) ω
        = (G a).indicator 1 (fun s => h s x ω) *
          ENNReal.ofReal (Real.exp (a * h n x ω - a ^ 2 * n / 2)) := by
      intro ω
      by_cases hm : Yx ω ∈ G a
      · rw [Set.indicator_of_mem (show ω ∈ Yx ⁻¹' G a from hm),
          Set.indicator_of_mem (show (fun s => h s x ω) ∈ G a from hm), Pi.one_apply, one_mul]
      · rw [Set.indicator_of_notMem (show ω ∉ Yx ⁻¹' G a from hm),
          Set.indicator_of_notMem (show (fun s => h s x ω) ∉ G a from hm), zero_mul]
    rw [lintegral_congr e, htilt, ← lintegral_indicator_one ((hGm 0).preimage hYxm)]
    refine lintegral_congr fun ω => ?_
    by_cases hm : Yx ω ∈ G 0
    · rw [Set.indicator_of_mem ((hshift ω).2 hm),
        Set.indicator_of_mem (show ω ∈ Yx ⁻¹' G 0 from hm), Pi.one_apply, Pi.one_apply]
    · rw [Set.indicator_of_notMem (fun hc => hm ((hshift ω).1 hc)),
        Set.indicator_of_notMem (show ω ∉ Yx ⁻¹' G 0 from hm)]
  -- one Brownian path
  set Yw : Ω' → ℝ → ℝ := fun ω s => W (cl s).toNNReal ω with hYw
  have hid : IdentDistrib Yx Yw P P' := by
    refine W08_return_identDistrib hgauss
      (hW.isGaussianProcess.comp_right (fun s : ℝ => (cl s).toNNReal))
      (fun s => hI.measurable_h s x) (fun s => hWm _) (fun s => hI.centred_h s x)
      (fun s => hW.toIsPreBrownianReal.integral_eval _) (fun s s' => ?_)
    have e1 : ∀ ω, h s x ω * h s' x ω = h (cl s) x ω * h (cl s') x ω := fun ω => by
      simp only [hcl, hn]
      rw [← hI.clamp s x ω, ← hI.clamp s' x ω]
    rw [integral_congr_ae (Eventually.of_forall e1), W08_return_cov hW,
      hI.cov_h _ (hclI s) _ (hclI s'), h3 χ hχ N hN x _ (hclI s) _ (hclI s'), NNReal.coe_min,
      Real.coe_toNNReal _ (hclI s).1,
      Real.coe_toNNReal _ (hclI s').1]
  rw [hlhs, hid.measure_mem_eq (hGm 0)]
  refine le_trans (measure_mono_ae ?_) (hC n b k hb hk hkn)
  filter_upwards [hW.cont] with ω hω hmem
  obtain ⟨hbelow, hend, q, hq⟩ := hmem
  have hF : ContinuousOn (fun s : ℝ => W s.toNNReal ω - curve n B s) (Set.Icc 0 n) :=
    (hω.comp continuous_real_toNNReal).continuousOn.sub (W08_return_curve_cont n B)
  have hall : ∀ s ∈ Set.Icc 0 n, W s.toNNReal ω - curve n B s ≤ 0 := by
    refine (W08_return_rat hn0 hF).2 fun q => ?_
    have h := hbelow q
    rw [zero_mul, sub_zero] at h
    simp only [hYw, hclid _ (hclI q)] at h
    exact sub_nonpos.2 h
  refine ⟨fun u hu => ?_, ?_, ?_⟩
  · have h := hall u ⟨u.2, hu⟩
    rw [Real.toNNReal_coe] at h
    exact sub_nonpos.1 h
  · rw [zero_mul, sub_zero] at hend
    simpa only [hYw, hclid n hnI] using hend
  · rw [zero_mul, sub_zero] at hq
    simp only [hYw, hclid _ (hsubI (hckI q))] at hq
    have h0 : 0 ≤ ck q := hk0.trans (hckI q).1
    refine ⟨(ck q).toNNReal, ?_, ?_, hq⟩
    · rw [Real.coe_toNNReal _ h0]
      exact (hckI q).1
    · rw [Real.coe_toNNReal _ h0]
      exact (hckI q).2

end D4
