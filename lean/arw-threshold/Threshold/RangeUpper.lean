/-
The upper bound for the range: at a density `t ≥ s` the range is at least `n` with probability
at most a constant times `t - s + n ^ (-1/2)`.
-/
import Threshold.KlBern
import ArwDensity.StackProb

open MeasureTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwThreshold

variable {d : ℕ}

/-- When the first instruction at the origin is a sleep, only the origin is visited. -/
private lemma R_le_one_of_sleep (ω : Env d) (h : ω.2 0 0 = none) : R ω ≤ 1 := by
  have h0 : toppleAt d (stk ω) (initState ω.1, fun _ => 0) 0
      = (Function.update (initState ω.1) 0 none, Function.update (fun _ => 0) 0 1) := by
    have e : (stk ω).2 0 0 = none := h
    simp [toppleAt, e, useInstr, initState, sleepTry]
  have hdead : ∀ x, actives (Function.update (initState ω.1) 0 none x) = 0 := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [actives]
    · rw [Function.update_of_ne hx]
      unfold initState
      rw [ite_eq_right hx]
      split <;> simp [actives]
  have hinit : ∀ x, 0 < actives (initState ω.1 x) → x = 0 := by
    intro x hx
    by_contra hne
    unfold initState at hx
    rw [ite_eq_right hne] at hx
    split at hx <;> simp [actives] at hx
  have hsub : Visited ω ⊆ {0} := by
    rintro x ⟨l, hl, hx⟩
    match l, hl, hx with
    | [], _, hx => exact hinit x hx
    | a :: l, hl, hx =>
      have ha : a = 0 := hinit a (hl 0 (by simp))
      subst ha
      cases l with
      | nil =>
        have e : runList ω [0] = toppleAt d (stk ω) (initState ω.1, fun _ => 0) 0 := rfl
        rw [e, h0] at hx
        exact absurd hx (by rw [hdead x]; exact lt_irrefl 0)
      | cons b l =>
        have hb := hl 1 (by simp)
        have e : runList ω ((0 :: b :: l).take 1)
            = toppleAt d (stk ω) (initState ω.1, fun _ => 0) 0 := rfl
        rw [e, h0] at hb
        exact absurd hb (by rw [hdead]; exact lt_irrefl 0)
  unfold R
  exact (Set.encard_le_encard hsub).trans (Set.encard_singleton _).le

/-- The range is at least two with probability at most `1 - s`. -/
private lemma Pr_range_le (lam ρ : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam)
    (hP : IsProbabilityMeasure (law d lam ρ)) (n : ℕ) (hn : 2 ≤ n) :
    Pr d lam ρ {ω | (n : ℕ∞) ≤ R ω} ≤ 1 - sOf lam := by
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  have hst : IsProbabilityMeasure (stacksLaw d lam) := by
    unfold stacksLaw
    infer_instance
  set E : Set (Site d → ℕ → Instr d) := {ins | ins 0 0 = none} with hE
  have hm : Measurable fun ins : Site d → ℕ → Instr d => ins 0 0 :=
    (measurable_pi_apply 0).comp (measurable_pi_apply 0)
  have hEm : MeasurableSet E := hm (MeasurableSet.singleton none)
  have hstE : stacksLaw d lam E = ENNReal.ofReal (sOf lam) := by
    have e : (stacksLaw d lam).map (fun ins => ins 0 0) = instrLaw d lam := by
      have e' : (fun ins : Site d → ℕ → Instr d => ins 0 0)
          = (fun f : ℕ → Instr d => f 0) ∘ fun ins => ins 0 := rfl
      rw [e', ← Measure.map_map (measurable_pi_apply 0) (measurable_pi_apply 0)]
      unfold stacksLaw
      rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
    have e'' : stacksLaw d lam E = instrLaw d lam {none} := by
      rw [← e, Measure.map_apply hm (MeasurableSet.singleton none)]
      rfl
    have hz : ∀ p : Fin d × Bool, (some p : Instr d) ∉ ({none} : Set (Instr d)) := by simp
    rw [e'']
    simp [instrLaw, sOf, hz]
  set A : Measure (Site d → Bool) := Measure.infinitePi fun _ : Site d => coin ρ with hA
  have hlaw : law d lam ρ = A.prod (stacksLaw d lam) := rfl
  have hA1 : A Set.univ = 1 := by
    have h := hP.measure_univ
    rwa [hlaw, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ (μ := stacksLaw d lam),
      mul_one] at h
  have hlawE : (law d lam ρ).real (Prod.snd ⁻¹' E) = sOf lam := by
    have e : (Prod.snd ⁻¹' E : Set (Env d)) = Set.univ ×ˢ E := by
      ext ω
      simp
    rw [measureReal_def, e, hlaw, Measure.prod_prod, hA1, one_mul, hstE, ENNReal.toReal_ofReal]
    unfold sOf
    positivity
  have hsub : {ω : Env d | (n : ℕ∞) ≤ R ω} ⊆ (Prod.snd ⁻¹' E)ᶜ := by
    intro ω hω hmem
    have h1 : (n : ℕ∞) ≤ 1 := le_trans hω (R_le_one_of_sleep ω hmem)
    have h2 : n ≤ 1 := by exact_mod_cast h1
    omega
  unfold Pr
  refine (measureReal_mono hsub).trans ?_
  rw [probReal_compl_eq_one_sub (measurable_snd hEm), hlawE]

theorem RangeUpperStep_holds : RangeUpperStep := by
  intro hM hF hX _ _ lam hlam
  have hs0 : 0 < sOf lam := by unfold sOf; positivity
  have hs1 : sOf lam < 1 := by
    unfold sOf; rw [div_lt_one (by positivity)]; linarith
  set s : ℝ := sOf lam with hs
  set u : ℝ := 1 - s with hu
  have hu0 : 0 < u := by linarith
  have hm0 : 0 < min s u := lt_min hs0 hu0
  have hsu : 0 < s * u := mul_pos hs0 hu0
  refine ⟨2 / min s u + 2 * (1 + 8 / (s * u)), by positivity, fun d hd t ht n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set β : ℝ := (n : ℝ) ^ (-(1 / 2) : ℝ) with hβ
  have hβ0 : 0 < β := Real.rpow_pos_of_pos hn0 _
  have hnβ : (n : ℝ) * β ^ 2 = 1 := by
    have h : β ^ 2 = (n : ℝ)⁻¹ := by
      rw [hβ, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_neg_one]
      norm_num
    rw [h, mul_inv_cancel₀ hn0.ne']
  set α : ℝ := t - s + β with hα
  have hα0 : 0 < α := by have := ht.1; linarith
  have h8 : 0 < 8 / (s * u) := by positivity
  have h2m : 0 < 2 / min s u := by positivity
  obtain ⟨hPt, _⟩ := hM d lam t hd hlam ⟨le_trans hs0.le ht.1, ht.2⟩
  by_cases hbig : min s u / 2 ≤ α
  · have h1 : Pr d lam t {ω | (n : ℕ∞) ≤ R ω} ≤ 1 := measureReal_le_one
    have h2 : 1 ≤ 2 / min s u * α := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
      linarith
    refine h1.trans (h2.trans (mul_le_mul_of_nonneg_right ?_ hα0.le))
    linarith
  rw [not_le] at hbig
  have hαs : α < s / 2 := lt_of_lt_of_le hbig (by have := min_le_left s u; linarith)
  have hαu : α < u / 2 := lt_of_lt_of_le hbig (by have := min_le_right s u; linarith)
  have hβα : β ≤ α := by have := ht.1; linarith
  set r : ℝ := s - α with hr
  have hr0 : 0 < r := by linarith
  have hrI : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr0, by linarith⟩
  have htI : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hs0 ht.1, by linarith⟩
  have hn2 : 2 ≤ n := by
    by_contra h
    have : n = 1 := by omega
    have h1 : β = 1 := by rw [hβ, this]; simp
    linarith
  obtain ⟨hPr, hRm, _⟩ := hM d lam r hd hlam ⟨hr0.le, hrI.2.le⟩
  set p : ℝ := Pr d lam r {ω | (n : ℕ∞) ≤ R ω} with hp
  set q : ℝ := Pr d lam t {ω | (n : ℕ∞) ≤ R ω} with hq
  have hpI : p ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  -- the expected range below `s`
  have hER : ∫⁻ ω, (R ω : ℝ≥0∞) ∂law d lam r ≤ ENNReal.ofReal (1 / α) := by
    refine (hF d lam r hd hlam hr0.le (by rw [← hs]; linarith)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [← hs, show s - r = α by rw [hr]; ring]
    exact (div_le_div_iff_of_pos_right hα0).2 (by linarith)
  have hRm' : Measurable fun ω : Env d => (R ω : ℝ≥0∞) :=
    (Measurable.of_discrete (f := fun k : ℕ∞ => (k : ℝ≥0∞))).comp hRm
  have hpα : p ≤ α := by
    have h1 := mul_meas_ge_le_lintegral₀ (μ := law d lam r) hRm'.aemeasurable (n : ℝ≥0∞)
    have e : {ω : Env d | (n : ℝ≥0∞) ≤ (R ω : ℝ≥0∞)} = {ω | (n : ℕ∞) ≤ R ω} := by
      ext ω
      change ((n : ℕ∞) : ℝ≥0∞) ≤ (R ω : ℝ≥0∞) ↔ (n : ℕ∞) ≤ R ω
      exact ENat.toENNReal_le
    rw [e] at h1
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h1.trans hER)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity)] at h2
    change (n : ℝ) * p ≤ 1 / α at h2
    rw [le_div_iff₀ hα0] at h2
    have h3 : 1 ≤ (n : ℝ) * α ^ 2 := by
      rw [← hnβ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ0.le hβα 2) hn0.le
    have h4 : (n : ℝ) * α * p ≤ (n : ℝ) * α * α := by nlinarith
    exact le_of_mul_le_mul_left h4 (mul_pos hn0 hα0)
  set I : ℝ := ∫ ω, (((min (R ω) n).toNat : ℝ) - 1) ∂law d lam r with hI
  have hIα : I ≤ 1 / α := by
    set f : Env d → ℝ := fun ω => ((min (R ω) n).toNat : ℝ) with hf
    have hfm : Measurable f :=
      (Measurable.of_discrete (f := fun k : ℕ∞ => ((min k n).toNat : ℝ))).comp hRm
    have hfn : ∀ ω, f ω ≤ n := fun ω => by
      have h := ENat.toNat_le_toNat (min_le_right (R ω) n) (ENat.natCast_ne_top n)
      rw [ENat.toNat_natCast] at h
      exact Nat.cast_le.2 h
    have hfi : Integrable f (law d lam r) :=
      Integrable.of_bound hfm.aestronglyMeasurable (n : ℝ) (.of_forall fun ω => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hfn ω)
    have h1 : I ≤ ∫ ω, f ω ∂law d lam r :=
      integral_mono (hfi.sub (integrable_const 1)) hfi fun ω => by
        change f ω - 1 ≤ f ω
        linarith
    refine h1.trans ?_
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun ω => by positivity)
      hfm.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans ?_ hER)
    refine lintegral_mono fun ω => ?_
    have h2 : (((min (R ω) n).toNat : ℕ) : ℕ∞) ≤ R ω :=
      le_trans (ENat.natCast_toNat_le_self _) (min_le_left _ _)
    change ENNReal.ofReal (((min (R ω) n).toNat : ℕ) : ℝ) ≤ (R ω : ℝ≥0∞)
    rw [ENNReal.ofReal_natCast]
    exact ENat.toENNReal_le.2 h2
  -- the entropy
  have hH : klBern p q ≤ 8 / (s * u) * α := by
    have h1 := hX d lam hd hlam n hn r t hrI htI
    rw [← hp, ← hq, ← hI] at h1
    have hk0 : 0 ≤ klBern r t := klBern_nonneg ⟨hr0.le, hrI.2.le⟩ htI
    have htr : t - r = α + (t - s) := by rw [hr]; ring
    have htr0 : 0 ≤ t - r := by have := ht.1; linarith
    have htr2 : t - r ≤ 2 * α := by linarith
    have hden : s * u / 2 ≤ t * (1 - t) := by
      have h3 : u / 2 ≤ 1 - t := by linarith
      have h4 := mul_le_mul ht.1 h3 (by positivity) htI.1.le
      linarith
    have hk : klBern r t ≤ 8 * α ^ 2 / (s * u) := by
      refine (klBern_le_sq hrI htI).trans ?_
      have h5 : (r - t) ^ 2 ≤ 4 * α ^ 2 := by
        have := pow_le_pow_left₀ htr0 htr2 2
        nlinarith
      refine (div_le_div₀ (by positivity) h5 (by positivity) hden).trans (le_of_eq ?_)
      have := hs0.ne'
      have := hu0.ne'
      field_simp
      ring
    refine h1.trans ((mul_le_mul_of_nonneg_left hIα hk0).trans ?_)
    refine (mul_le_mul_of_nonneg_right hk (by positivity)).trans (le_of_eq ?_)
    have := hα0.ne'
    have := hs0.ne'
    have := hu0.ne'
    field_simp
  -- the comparison of the two probabilities
  have hqα : q ≤ 2 * (1 + 8 / (s * u)) * α := by
    have hq0 : 0 ≤ q := measureReal_nonneg
    rcases hq0.eq_or_lt with h | h
    · rw [← h]; positivity
    have hq1 : q < 1 := by
      have := Pr_range_le lam t hd hlam hPt n hn2
      rw [← hq, ← hs] at this
      linarith
    have h1 := klBern_ge_event hpI ⟨h, hq1⟩
    have he : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      have := Real.add_one_le_exp 1
      exact inv_anti₀ (by norm_num) (by linarith)
    have h2 : q / 2 ≤ (1 - Real.exp (-1)) * q := by
      have := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - Real.exp (-1) by linarith) hq0
      linarith
    linarith
  refine hqα.trans (mul_le_mul_of_nonneg_right ?_ hα0.le)
  linarith

end ArwThreshold
