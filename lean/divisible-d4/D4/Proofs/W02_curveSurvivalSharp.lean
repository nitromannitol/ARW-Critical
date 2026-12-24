-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
import D4.Proofs.W01_curveSurvival
import LatticeProb.Prob.BrownianPathLaws.BrownianExpMartingale
import LatticeProb.Prob.BrownianExcursions.BoundedStopping

/-! W02 (l.551-563): the survival bound without the logarithm. -/

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- A pre-Brownian motion is a martingale for its natural filtration. -/
lemma W02_martingale (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    Martingale B (LatticeProb.brownianFiltration B hm) P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hsa : StronglyAdapted (LatticeProb.brownianFiltration B hm) B :=
    Filtration.stronglyAdapted_natural (fun t => (hm t).stronglyMeasurable)
  have hint : ∀ t, Integrable (B t) P := fun t =>
    (hB.isGaussianProcess.hasGaussianLaw_eval t).integrable
  refine ⟨hsa, fun s t hst => ?_⟩
  have hDm : StronglyMeasurable[MeasurableSpace.comap (B t - B s) inferInstance] (B t - B s) :=
    (comap_measurable _).stronglyMeasurable
  have hcond : P[B t - B s | LatticeProb.brownianFiltration B hm s]
      =ᵐ[P] fun _ => ∫ ω, (B t - B s) ω ∂P :=
    condExp_indep_eq (((hm t).sub (hm s)).comap_le)
      ((LatticeProb.brownianFiltration B hm).le s) hDm
      (LatticeProb.brownian_indep_filtration_sub hB hm hst).symm
  have h0 : ∫ ω, (B t - B s) ω ∂P = 0 := by
    rw [integral_sub' (hint t) (hint s), hB.integral_eval, hB.integral_eval, sub_zero]
  have hself : P[B s | LatticeProb.brownianFiltration B hm s] = B s :=
    condExp_of_stronglyMeasurable ((LatticeProb.brownianFiltration B hm).le s) (hsa s) (hint s)
  have hadd := condExp_add (hint s) ((hint t).sub (hint s))
    (LatticeProb.brownianFiltration B hm s)
  rw [add_sub_cancel] at hadd
  filter_upwards [hadd, hcond] with ω h1 h2
  rw [h1, Pi.add_apply, hself, h2, h0, add_zero]

/-- A countable set of times in `[0, i]` which sees every strict lower bound. -/
lemma W02_dense (i : ℝ≥0) : ∃ J : Set ℝ≥0, J.Countable ∧ i ∈ J ∧ (∀ q ∈ J, q ≤ i) ∧
    ∀ f : ℝ≥0 → ℝ, Continuous f → ∀ s ≤ i, ∀ c, c < f s → ∃ q ∈ J, c < f q := by
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  refine ⟨Q ∩ Set.Iio i ∪ {i}, (hQc.mono Set.inter_subset_left).union (Set.countable_singleton i),
    Or.inr rfl, ?_, ?_⟩
  · rintro q (h | h)
    · exact le_of_lt h.2
    · exact le_of_eq h
  · intro f hf s hs c hc
    rcases hs.lt_or_eq with h | rfl
    · have hopen : IsOpen (Set.Iio i ∩ f ⁻¹' Set.Ioi c) :=
        isOpen_Iio.inter (isOpen_Ioi.preimage hf)
      obtain ⟨q, hq1, hq2⟩ := hQd.inter_open_nonempty _ hopen ⟨s, h, hc⟩
      exact ⟨q, Or.inl ⟨hq2, hq1.1⟩, hq1.2⟩
    · exact ⟨s, Or.inr rfl, hc⟩

/-- A bound at the times of the countable set holds at all times. -/
lemma W02_forall (i : ℝ≥0) {J : Set ℝ≥0}
    (hJ : ∀ f : ℝ≥0 → ℝ, Continuous f → ∀ s ≤ i, ∀ c, c < f s → ∃ q ∈ J, c < f q)
    {f g : ℝ≥0 → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ q ∈ J, f q ≤ g q) :
    ∀ s ≤ i, f s ≤ g s := by
  intro s hs
  by_contra hcon
  obtain ⟨q, hq, h1⟩ := hJ (fun u => f u - g u) (hf.sub hg) s hs 0 (by linarith [not_le.1 hcon])
  have := h q hq
  linarith

lemma W02_curve_cont (e : ℝ) : Continuous fun s : ℝ≥0 => e + 4 * Real.log (1 + (s : ℝ)) := by
  refine continuous_const.add (continuous_const.mul ?_)
  refine Continuous.log (by fun_prop) fun s => ?_
  have := s.coe_nonneg
  positivity

/-- The first contact with the curve, or `T`. -/
noncomputable def W02_sigma (B : ℝ≥0 → Ω → ℝ) (e : ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  sInf {s : ℝ≥0 | e + 4 * Real.log (1 + (s : ℝ)) ≤ B s ω ∨ T ≤ s}

omit [MeasurableSpace Ω] in
lemma W02_sigma_le (e : ℝ) (T : ℝ≥0) (ω : Ω) : W02_sigma B e T ω ≤ T :=
  csInf_le (OrderBot.bddBelow _) (Or.inr le_rfl)

omit [MeasurableSpace Ω] in
lemma W02_sigma_mem (hc : ∀ ω, Continuous fun t => B t ω) (e : ℝ) (T : ℝ≥0) (ω : Ω) :
    e + 4 * Real.log (1 + (W02_sigma B e T ω : ℝ)) ≤ B (W02_sigma B e T ω) ω
      ∨ T ≤ W02_sigma B e T ω := by
  have hcl : IsClosed {s : ℝ≥0 | e + 4 * Real.log (1 + (s : ℝ)) ≤ B s ω ∨ T ≤ s} :=
    (isClosed_le (W02_curve_cont e) (hc ω)).union isClosed_Ici
  exact hcl.csInf_mem ⟨T, Or.inr le_rfl⟩ (OrderBot.bddBelow _)

omit [MeasurableSpace Ω] in
lemma W02_before (e : ℝ) (T : ℝ≥0) (ω : Ω) {s : ℝ≥0} (hs : s < W02_sigma B e T ω) :
    B s ω < e + 4 * Real.log (1 + (s : ℝ)) := by
  by_contra h
  have hmem : s ∈ {u : ℝ≥0 | e + 4 * Real.log (1 + (u : ℝ)) ≤ B u ω ∨ T ≤ u} :=
    Or.inl (not_lt.1 h)
  exact absurd (show W02_sigma B e T ω ≤ s from csInf_le (OrderBot.bddBelow _) hmem) (not_le.2 hs)

omit [MeasurableSpace Ω] in
lemma W02_below (hc : ∀ ω, Continuous fun t => B t ω) (h0 : ∀ ω, B 0 ω = 0) {e : ℝ}
    (he : 0 ≤ e) (T : ℝ≥0) (ω : Ω) :
    B (W02_sigma B e T ω) ω ≤ e + 4 * Real.log (1 + (W02_sigma B e T ω : ℝ)) := by
  set σ := W02_sigma B e T ω with hσ
  rcases eq_or_ne σ 0 with h | h
  · rw [h, h0]
    simpa using he
  have hpos : 0 < σ := pos_iff_ne_zero.2 h
  have hcl : IsClosed {s : ℝ≥0 | B s ω ≤ e + 4 * Real.log (1 + (s : ℝ))} :=
    isClosed_le (hc ω) (W02_curve_cont e)
  have hsub : Set.Iio σ ⊆ {s : ℝ≥0 | B s ω ≤ e + 4 * Real.log (1 + (s : ℝ))} :=
    fun s hs => (W02_before e T ω hs).le
  have hmem : σ ∈ closure (Set.Iio σ) := by
    rw [closure_Iio' (show (Set.Iio σ).Nonempty from ⟨0, hpos⟩)]
    exact Set.mem_Iic.2 le_rfl
  exact closure_minimal hsub hcl hmem

lemma W02_isStoppingTime (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous fun t => B t ω)
    (e : ℝ) (T : ℝ≥0) :
    IsStoppingTime (LatticeProb.brownianFiltration B hm)
      (fun ω => (W02_sigma B e T ω : WithTop ℝ≥0)) := by
  intro i
  have hsa : StronglyAdapted (LatticeProb.brownianFiltration B hm) B :=
    Filtration.stronglyAdapted_natural (fun t => (hm t).stronglyMeasurable)
  rcases le_or_gt T i with h | h
  · have : {ω | (W02_sigma B e T ω : WithTop ℝ≥0) ≤ (i : WithTop ℝ≥0)} = Set.univ := by
      refine Set.eq_univ_of_forall fun ω => ?_
      exact WithTop.coe_le_coe.2 ((W02_sigma_le e T ω).trans h)
    rw [this]
    exact MeasurableSet.univ
  obtain ⟨J, hJc, -, hJi, hJ⟩ := W02_dense i
  have key : {ω | (W02_sigma B e T ω : WithTop ℝ≥0) ≤ (i : WithTop ℝ≥0)}
      = ⋂ n : ℕ, ⋃ q ∈ J,
        {ω | -(1 / ((n : ℝ) + 1)) < B q ω - (e + 4 * Real.log (1 + (q : ℝ)))} := by
    ext ω
    have hY : Continuous fun s : ℝ≥0 => B s ω - (e + 4 * Real.log (1 + (s : ℝ))) :=
      (hc ω).sub (W02_curve_cont e)
    simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe, Set.mem_iInter, Set.mem_iUnion, exists_prop]
    constructor
    · intro hle n
      have hhit : e + 4 * Real.log (1 + (W02_sigma B e T ω : ℝ)) ≤ B (W02_sigma B e T ω) ω := by
        refine (W02_sigma_mem hc e T ω).resolve_right fun hT => ?_
        exact absurd (hT.trans hle) (not_le.2 h)
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact hJ _ hY _ hle _ (by linarith)
    · intro hall
      obtain ⟨s0, hs0, hmax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := i)).exists_isMaxOn
        ⟨0, le_rfl, zero_le⟩ hY.continuousOn
      have h0 : 0 ≤ B s0 ω - (e + 4 * Real.log (1 + (s0 : ℝ))) := by
        by_contra hneg
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.2 (not_le.1 hneg))
        obtain ⟨q, hq, hq'⟩ := hall n
        have h1 := hmax (show q ∈ Set.Icc (0 : ℝ≥0) i from ⟨zero_le, hJi q hq⟩)
        simp only [Set.mem_ofPred_eq] at h1
        linarith
      refine le_trans (csInf_le (OrderBot.bddBelow _) ?_) hs0.2
      exact Or.inl (by linarith)
  rw [key]
  refine MeasurableSet.iInter fun n => MeasurableSet.biUnion hJc fun q hq => ?_
  have hq' : Measurable[LatticeProb.brownianFiltration B hm i] (B q) :=
    ((hsa q).mono ((LatticeProb.brownianFiltration B hm).mono (hJi q hq))).measurable
  exact measurableSet_lt measurable_const (hq'.sub_const _)

/-- `log (1 + x)` by dyadic levels. -/
lemma W02_log_dyadic (M : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 2 ^ M - 1) :
    Real.log (1 + x) ≤ Real.log 2 * ∑ j ∈ Finset.range M, (if (2 : ℝ) ^ j - 1 < x then 1 else 0) :=
        by
  induction M with
  | zero =>
    have : x = 0 := by
      rw [pow_zero, sub_self] at hx
      exact le_antisymm hx hx0
    simp [this]
  | succ M ih =>
    rw [Finset.sum_range_succ]
    rcases le_or_gt x (2 ^ M - 1) with h | h
    · refine (ih h).trans (mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by norm_num)))
      rw [ite_eq_right (not_lt.2 h), add_zero]
    · have hall : ∀ j ∈ Finset.range M, (if (2 : ℝ) ^ j - 1 < x then (1 : ℝ) else 0) = 1 := by
        intro j hj
        refine ite_eq_left (lt_of_le_of_lt ?_ h)
        have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (Finset.mem_range.1 hj).le
        linarith
      rw [Finset.sum_congr rfl hall, ite_eq_left h, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul,
        mul_one]
      have h1 : Real.log (1 + x) ≤ Real.log (2 ^ (M + 1)) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_pow] at h1
      push_cast at h1
      linarith

/-- The mean of the gap at the first contact (l.556-561). -/
lemma W02_gap (h1 : W01_curveSurvival) :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ), IsPreBrownianReal B P → (∀ t, Measurable (B t)) →
      (∀ ω, Continuous fun t => B t ω) → (∀ ω, B 0 ω = 0) →
      ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ (d : ℝ) (T : ℝ≥0), 0 ≤ d →
        Integrable (fun ω => d + 1 + 4 * Real.log (1 + (W02_sigma B (d + 1) T ω : ℝ))
          - B (W02_sigma B (d + 1) T ω) ω) P ∧
        ∫ ω, (d + 1 + 4 * Real.log (1 + (W02_sigma B (d + 1) T ω : ℝ))
          - B (W02_sigma B (d + 1) T ω) ω) ∂P ≤ C1 * (1 + d) := by
  intro Ω _ P _ B hB hm hc h0
  obtain ⟨C, hC⟩ := h1 Ω P B ⟨hB, Eventually.of_forall hc⟩
  set r : ℝ := (Real.sqrt 2)⁻¹ with hr
  have hs2 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]; norm_num
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hr]; exact inv_lt_one_of_one_lt₀ hs2
  have hsum : Summable fun j : ℕ => (1 + (j : ℝ)) * r ^ j := by
    have h2 := summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖r‖ < 1 by rwa [Real.norm_eq_abs, abs_of_nonneg hr0])
    refine ((summable_geometric_of_lt_one hr0 hr1).add h2).congr fun j => ?_
    rw [pow_one]; ring
  set K : ℝ := ∑' j : ℕ, (1 + (j : ℝ)) * r ^ j with hK
  have hK0 : 0 ≤ K := tsum_nonneg fun j => by positivity
  refine ⟨1 + 8 * |C| * K, by positivity, fun d T hd => ?_⟩
  set e : ℝ := d + 1 with he
  set σ : Ω → ℝ≥0 := W02_sigma B e T with hσ
  have hst := W02_isStoppingTime hm hc e T
  have hopt := LatticeProb.bounded_stopping_integrable_and_integral_eq_terminal
    (W02_martingale hB hm) hst T (fun ω => WithTop.coe_le_coe.2 (W02_sigma_le e T ω))
    (Eventually.of_forall fun ω t => (hc ω).continuousWithinAt)
  have hsv : stoppedValue B (fun ω => (W02_sigma B e T ω : WithTop ℝ≥0))
      = fun ω => B (σ ω) ω := rfl
  rw [hsv] at hopt
  obtain ⟨hBi, hB0⟩ := hopt
  rw [hB.integral_eval] at hB0
  have hσm : Measurable σ := by
    have h3 : Measurable fun ω => (σ ω : WithTop ℝ≥0) := hst.measurable'
    exact (WithTop.measurable_untopA).comp h3
  have hlm : Measurable fun ω => Real.log (1 + (σ ω : ℝ)) :=
    Real.measurable_log.comp (measurable_const.add (measurable_coe_nnreal_real.comp hσm))
  have hl0 : ∀ ω, 0 ≤ Real.log (1 + (σ ω : ℝ)) := fun ω =>
    Real.log_nonneg (by linarith [(σ ω).coe_nonneg])
  have hli : Integrable (fun ω => Real.log (1 + (σ ω : ℝ))) P := by
    refine Integrable.of_bound hlm.aestronglyMeasurable (Real.log (1 + (T : ℝ)))
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hl0 ω)]
    refine Real.log_le_log (by positivity) ?_
    have : (σ ω : ℝ) ≤ T := by exact_mod_cast W02_sigma_le e T ω
    linarith
  have hlog : ∫ ω, Real.log (1 + (σ ω : ℝ)) ∂P ≤ |C| * (d + 2) * K := by
    obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt ((T : ℝ) + 1) (show (1 : ℝ) < 2 by norm_num)
    set E : ℕ → Set Ω := fun j => {ω | (2 : ℝ) ^ j - 1 < (σ ω : ℝ)} with hE
    have hEm : ∀ j, MeasurableSet (E j) := fun j =>
      measurableSet_lt measurable_const (measurable_coe_nnreal_real.comp hσm)
    have hEi : ∀ j, Integrable ((E j).indicator fun _ => (1 : ℝ)) P := fun j =>
      (integrable_const _).indicator (hEm j)
    have hpt : ∀ ω, Real.log (1 + (σ ω : ℝ))
        ≤ Real.log 2 * ∑ j ∈ Finset.range M, (E j).indicator (fun _ => (1 : ℝ)) ω := by
      intro ω
      have h2 : (σ ω : ℝ) ≤ T := by exact_mod_cast W02_sigma_le e T ω
      refine (W02_log_dyadic M _ (σ ω).coe_nonneg (by linarith)).trans_eq ?_
      congr 1
    have hP : ∀ j : ℕ, P.real (E j) ≤ |C| * (d + 2) * ((1 + (j : ℝ)) * r ^ j) := by
      intro j
      have h1j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      set s : ℝ≥0 := ((2 : ℝ) ^ j - 1).toNNReal with hs
      have hsR : (s : ℝ) = 2 ^ j - 1 := Real.coe_toNNReal _ (by linarith)
      have hsub : E j ⊆ {ω | ∀ u ≤ s, B u ω ≤ e + 4 * Real.log (1 + (u : ℝ))} := by
        intro ω hω u hu
        refine (W02_before e T ω (lt_of_le_of_lt hu ?_)).le
        rw [← NNReal.coe_lt_coe, hsR]
        exact hω
      have h3 := (measure_mono (μ := P) hsub).trans (hC e s (by positivity))
      have h1s : 1 + (s : ℝ) = 2 ^ j := by rw [hsR]; ring
      have hlogs : Real.log (1 + (s : ℝ)) ≤ j := by
        rw [h1s, Real.log_pow]
        have h2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
          linarith
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) h2
      have hlogs0 : 0 ≤ Real.log (1 + (s : ℝ)) :=
        Real.log_nonneg (by linarith [s.coe_nonneg])
      have hpow : (1 + (s : ℝ)) ^ (-(1 : ℝ) / 2) = r ^ j := by
        rw [h1s, neg_div, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, hr, inv_pow]
        congr 1
        rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm,
          pow_mul, Real.sq_sqrt (by norm_num)]
      rw [hpow] at h3
      have h4 : C * (e + 1 + Real.log (1 + (s : ℝ))) * r ^ j
          ≤ |C| * (d + 2) * ((1 + (j : ℝ)) * r ^ j) := by
        have h5 : e + 1 + Real.log (1 + (s : ℝ)) ≤ (d + 2) * (1 + (j : ℝ)) := by
          have h6 : 0 ≤ (d + 1) * (j : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
          rw [he]; linarith
        have h7 : C * (e + 1 + Real.log (1 + (s : ℝ)))
            ≤ |C| * ((d + 2) * (1 + (j : ℝ))) :=
          mul_le_mul (le_abs_self C) h5 (by rw [he]; linarith) (abs_nonneg C)
        exact (mul_le_mul_of_nonneg_right h7 (pow_nonneg hr0 j)).trans_eq (by ring)
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h3.trans ?_)
      exact ENNReal.ofReal_le_ofReal h4
    have hint : Integrable
        (fun ω => Real.log 2 * ∑ j ∈ Finset.range M, (E j).indicator (fun _ => (1 : ℝ)) ω) P :=
      (integrable_finsetSum _ fun j _ => hEi j).const_mul _
    refine (integral_mono hli hint hpt).trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun j _ => hEi j]
    have h2 : ∀ j ∈ Finset.range M, ∫ ω, (E j).indicator (fun _ => (1 : ℝ)) ω ∂P
        ≤ |C| * (d + 2) * ((1 + (j : ℝ)) * r ^ j) := by
      intro j _
      rw [integral_indicator_const _ (hEm j), smul_eq_mul, mul_one]
      exact hP j
    have h3 := Finset.sum_le_sum h2
    rw [← Finset.mul_sum] at h3
    have h4 : ∑ j ∈ Finset.range M, (1 + (j : ℝ)) * r ^ j ≤ K :=
      hsum.sum_le_tsum _ fun j _ => by positivity
    have h5 : 0 ≤ ∑ j ∈ Finset.range M, ∫ ω, (E j).indicator (fun _ => (1 : ℝ)) ω ∂P :=
      Finset.sum_nonneg fun j _ => integral_nonneg fun ω =>
        Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have h6 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    refine (mul_le_of_le_one_left h5 h6).trans (h3.trans ?_)
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  have hi1 : Integrable (fun ω => e + 4 * Real.log (1 + (σ ω : ℝ))) P :=
    (integrable_const e).add (hli.const_mul 4)
  refine ⟨hi1.sub hBi, ?_⟩
  rw [integral_sub hi1 hBi, hB0, sub_zero, integral_add (integrable_const e) (hli.const_mul 4),
    integral_const, probReal_univ, one_smul, integral_const_mul]
  have h7 : 0 ≤ |C| * K := mul_nonneg (abs_nonneg _) hK0
  have h8 : |C| * (d + 2) * K ≤ 2 * (|C| * K) * (1 + d) := by
    have : 0 ≤ (|C| * K) * d := mul_nonneg h7 hd
    linarith [show |C| * (d + 2) * K = (|C| * K) * d + 2 * (|C| * K) by ring,
      show 2 * (|C| * K) * (1 + d) = 2 * ((|C| * K) * d) + 2 * (|C| * K) by ring]
  have h9 : (1 + 8 * |C| * K) * (1 + d) = (1 + d) + 4 * (2 * (|C| * K) * (1 + d)) := by ring
  linarith

/-- The constant boundary over the last half (l.561-563). -/
lemma W02_lastHalf [IsProbabilityMeasure P] (hB : IsPreBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous fun t => B t ω) (h0 : ∀ ω, B 0 ω = 0)
    {d : ℝ} (hd : 0 ≤ d) {H : ℝ≥0} (hH : 0 < H)
    (hGi : Integrable (fun ω => d + 1 + 4 * Real.log (1 + (W02_sigma B (d + 1) H ω : ℝ))
      - B (W02_sigma B (d + 1) H ω) ω) P) :
    P {ω | ∀ s ≤ H + H, B s ω ≤ d + 4 * Real.log (1 + (s : ℝ))} ≤ ENNReal.ofReal
      (((∫ ω, (d + 1 + 4 * Real.log (1 + (W02_sigma B (d + 1) H ω : ℝ))
        - B (W02_sigma B (d + 1) H ω) ω) ∂P) + 3) / Real.sqrt H) := by
  classical
  set G : Ω → ℝ := fun ω => d + 1 + 4 * Real.log (1 + (W02_sigma B (d + 1) H ω : ℝ))
    - B (W02_sigma B (d + 1) H ω) ω with hG
  have hsH : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hH)
  set curve : ℝ≥0 → ℝ := fun s => d + 4 * Real.log (1 + (s : ℝ)) with hcurve
  have hcc : Continuous curve := W02_curve_cont d
  obtain ⟨J, hJc, hHJ, hJi, hJ⟩ := W02_dense H
  set X : Ω → (Set.Iic H → ℝ) := fun ω j => B j ω with hX
  set W : Ω → (ℝ≥0 → ℝ) := fun ω u => B (H + u) ω - B H ω with hW
  have hXm : Measurable X := measurable_pi_iff.2 fun j => hm _
  have hWm : Measurable W := measurable_pi_iff.2 fun u => (hm _).sub (hm _)
  have hind : IndepFun X W P := (hB.indepFun_shift H).symm
  have hWB : IsPreBrownianReal (fun u ω => B (H + u) ω - B H ω) P := hB.shift H
  set HH : Set.Iic H := ⟨H, Set.mem_Iic.2 le_rfl⟩ with hHH
  set A : Set (Set.Iic H → ℝ) := {x | ∀ j (hj : j ∈ J), x ⟨j, hJi j hj⟩ ≤ curve j} with hA
  set S : Set ((Set.Iic H → ℝ) × (ℝ≥0 → ℝ)) :=
    {p | p.1 ∈ A ∧ ∀ u ∈ J, p.2 u ≤ curve H - p.1 HH + 3} with hS
  have hAm : MeasurableSet A := by
    have : A = ⋂ j ∈ J, ⋂ hj : j ∈ J, {x : Set.Iic H → ℝ | x ⟨j, hJi j hj⟩ ≤ curve j} := by
      ext x
      simp only [hA, Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h j _ hj => h j hj, fun h j hj => h j hj hj⟩
    rw [this]
    exact MeasurableSet.biInter hJc fun j _ => MeasurableSet.iInter fun hj =>
      measurableSet_le (measurable_pi_apply _) measurable_const
  have hSm : MeasurableSet S := by
    have : S = (Prod.fst ⁻¹' A) ∩ ⋂ u ∈ J,
        {p : (Set.Iic H → ℝ) × (ℝ≥0 → ℝ) | p.2 u ≤ curve H - p.1 HH + 3} := by
      ext p
      simp only [hS, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter]
    rw [this]
    refine (measurable_fst hAm).inter (MeasurableSet.biInter hJc fun u _ => ?_)
    exact measurableSet_le ((measurable_pi_apply u).comp measurable_snd)
      ((measurable_const.sub ((measurable_pi_apply HH).comp measurable_fst)).add_const 3)
  have hsub : {ω | ∀ s ≤ H + H, B s ω ≤ d + 4 * Real.log (1 + (s : ℝ))}
      ⊆ (fun ω => (X ω, W ω)) ⁻¹' S := by
    intro ω hω
    refine ⟨fun j hj => hω j ((hJi j hj).trans le_self_add), fun u hu => ?_⟩
    have h1 := hω (H + u) (add_le_add_right (hJi u hu) H)
    have h2 : Real.log (1 + ((H + u : ℝ≥0) : ℝ)) ≤ Real.log 2 + Real.log (1 + (H : ℝ)) := by
      have hu' : (u : ℝ) ≤ H := by exact_mod_cast hJi u hu
      have hH0 := H.coe_nonneg
      have hu0 := u.coe_nonneg
      rw [← Real.log_mul (by norm_num) (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      push_cast
      linarith
    have h3 := Real.log_two_lt_d9
    show B (H + u) ω - B H ω ≤ curve H - B H ω + 3
    simp only [hcurve]
    linarith
  have hslice : ∀ x, (P.map W) (Prod.mk x ⁻¹' S)
      ≤ A.indicator (fun x => ENNReal.ofReal ((curve H - x HH + 3) / Real.sqrt H)) x := by
    intro x
    by_cases hx : x ∈ A
    swap
    · have : Prod.mk x ⁻¹' S = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun w hw => hx hw.1
      rw [this, measure_empty]
      exact zero_le
    rw [Set.indicator_of_mem hx]
    have hxH : x HH ≤ curve H := hx H hHJ
    set a : ℝ := curve H - x HH + 3 with ha
    have ha0 : 0 < a := by linarith
    have hm' : MeasurableSet (Prod.mk x ⁻¹' S) := measurable_prodMk_left hSm
    rw [Measure.map_apply hWm hm']
    have hsub' : W ⁻¹' (Prod.mk x ⁻¹' S) ⊆ {ω | ∀ u ≤ H, B (H + u) ω - B H ω ≤ a} := by
      intro ω hω u hu
      refine W02_forall H hJ (f := fun u => B (H + u) ω - B H ω) (g := fun _ => a) ?_
        continuous_const hω.2 u hu
      exact ((hc ω).comp (continuous_const.add continuous_id)).sub continuous_const
    refine (measure_mono hsub').trans ?_
    exact W01_level (B := fun u ω => B (H + u) ω - B H ω) hWB
      (fun u => (hm _).sub (hm _))
      (fun ω => ((hc ω).comp (continuous_const.add continuous_id)).sub continuous_const)
      (fun ω => by simp) hH ha0
  have hG0 : ∀ ω, 0 ≤ G ω := by
    intro ω
    have := W02_below hc h0 (show 0 ≤ d + 1 by linarith) H ω
    simp only [hG]
    linarith
  have hkey : ∀ ω, A.indicator (fun x => ENNReal.ofReal ((curve H - x HH + 3) / Real.sqrt H)) (X ω)
      ≤ ENNReal.ofReal ((G ω + 3) / Real.sqrt H) := by
    intro ω
    by_cases hx : X ω ∈ A
    swap
    · rw [Set.indicator_of_notMem hx]; exact zero_le
    rw [Set.indicator_of_mem hx]
    have hsurv : ∀ s ≤ H, B s ω ≤ curve s :=
      W02_forall H hJ (hc ω) hcc fun q hq => hx q hq
    have hσ : W02_sigma B (d + 1) H ω = H := by
      refine le_antisymm (W02_sigma_le _ _ _) ?_
      refine (W02_sigma_mem hc (d + 1) H ω).elim (fun h => ?_) id
      by_contra hlt
      have h2 := hsurv _ (not_le.1 hlt).le
      simp only [hcurve] at h2
      linarith
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hsH.le)
    simp only [hG, hσ, hcurve, hX, hHH]
    linarith
  have hGi' : Integrable (fun ω => (G ω + 3) / Real.sqrt H) P :=
    (hGi.add (integrable_const 3)).div_const _
  calc P {ω | ∀ s ≤ H + H, B s ω ≤ d + 4 * Real.log (1 + (s : ℝ))}
      ≤ P ((fun ω => (X ω, W ω)) ⁻¹' S) := measure_mono hsub
    _ = (P.map (fun ω => (X ω, W ω))) S := (Measure.map_apply (hXm.prodMk hWm) hSm).symm
    _ = ((P.map X).prod (P.map W)) S := by
        rw [(indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hWm.aemeasurable).1 hind]
    _ = ∫⁻ x, (P.map W) (Prod.mk x ⁻¹' S) ∂(P.map X) := Measure.prod_apply hSm
    _ ≤ ∫⁻ x, A.indicator (fun x => ENNReal.ofReal ((curve H - x HH + 3) / Real.sqrt H)) x
          ∂(P.map X) := lintegral_mono hslice
    _ = ∫⁻ ω, A.indicator (fun x => ENNReal.ofReal ((curve H - x HH + 3) / Real.sqrt H)) (X ω)
          ∂P := by
        refine lintegral_map (Measurable.indicator ?_ hAm) hXm
        exact ENNReal.measurable_ofReal.comp
          (((measurable_const.sub (measurable_pi_apply HH)).add_const 3).div_const _)
    _ ≤ ∫⁻ ω, ENNReal.ofReal ((G ω + 3) / Real.sqrt H) ∂P := lintegral_mono hkey
    _ = ENNReal.ofReal (∫ ω, (G ω + 3) / Real.sqrt H ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hGi' (Eventually.of_forall fun ω =>
          div_nonneg (by linarith [hG0 ω]) hsH.le)).symm
    _ = ENNReal.ofReal (((∫ ω, G ω ∂P) + 3) / Real.sqrt H) := by
        rw [integral_div, integral_add hGi (integrable_const 3), integral_const, probReal_univ,
          one_smul]

theorem W02_curveSurvivalSharp_holds (h1 : W01_curveSurvival) : W02_curveSurvivalSharp := by
  intro Ω _ P _ B hB
  obtain ⟨W, hWm, hW, hWc, hW0, hBW⟩ := W01_version hB
  obtain ⟨C1, hC1, hgap⟩ := W02_gap h1 Ω P W hW hWm hWc hW0
  refine ⟨2 * (C1 + 3), fun d t hd => ?_⟩
  have e : {ω | ∀ s ≤ t, B s ω ≤ d + 4 * Real.log (1 + s)}
      =ᵐ[P] {ω | ∀ s ≤ t, W s ω ≤ d + 4 * Real.log (1 + s)} := by
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [hBW] with ω h
    simp only [h]
  rw [measure_congr e]
  have htR : (0 : ℝ) ≤ t := t.coe_nonneg
  have hs1 : 0 < Real.sqrt (1 + (t : ℝ)) := Real.sqrt_pos.2 (by linarith)
  have hpow : (1 + (t : ℝ)) ^ (-(1 : ℝ) / 2) = (Real.sqrt (1 + (t : ℝ)))⁻¹ := by
    rw [neg_div, Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow]
  rw [hpow, ← div_eq_mul_inv]
  have hC : 2 ≤ 2 * (C1 + 3) * (1 + d) := by
    have h2 : 0 ≤ (C1 + 3) * d := mul_nonneg (by linarith) hd
    linarith [show 2 * (C1 + 3) * (1 + d) = 2 * (C1 + 3) + 2 * ((C1 + 3) * d) by ring]
  rcases lt_or_ge (t : ℝ) 1 with h | h
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    rw [le_div_iff₀ hs1, one_mul]
    have h2 : Real.sqrt (1 + (t : ℝ)) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    linarith
  set H : ℝ≥0 := t / 2 with hH
  have hHH : H + H = t := add_halves t
  have ht0 : 0 < t := by exact_mod_cast lt_of_lt_of_le one_pos h
  have hH0 : 0 < H := half_pos ht0
  obtain ⟨hGi, hG⟩ := hgap d H hd
  have h3 := W02_lastHalf hW hWm hWc hW0 hd hH0 hGi
  rw [hHH] at h3
  refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
  have hsH : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hH0)
  have h4 : Real.sqrt (1 + (t : ℝ)) ≤ 2 * Real.sqrt H := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt H.coe_nonneg, hH]
    push_cast
    linarith
  rw [div_le_div_iff₀ hsH hs1]
  have h5 : (∫ ω, (d + 1 + 4 * Real.log (1 + (W02_sigma W (d + 1) H ω : ℝ))
      - W (W02_sigma W (d + 1) H ω) ω) ∂P) + 3 ≤ (C1 + 3) * (1 + d) := by
    linarith [show (C1 + 3) * (1 + d) = C1 * (1 + d) + 3 + 3 * d by ring]
  refine (mul_le_mul_of_nonneg_right h5 hs1.le).trans ?_
  have h6 : 0 ≤ (C1 + 3) * (1 + d) := mul_nonneg (by linarith) (by linarith)
  refine (mul_le_mul_of_nonneg_left h4 h6).trans_eq ?_
  ring

end D4
