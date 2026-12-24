-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
The density of the measure of (eq:Db) at a real time, and what happens to it
after a time `t`: it is a function of the past and of the increments, the
increments are independent of the past, and their mean leaves the gap where it
was (l.496-502).  Used for M01 and M02.
-/
import D4.Pieces.Scales

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

variable {Ω : Type}

/-! ### Definitions -/

/-- The density of `approxMeasure`, at a real time `t`. -/
noncomputable def barrierDens (X : ℝ≥0 → E4 → Ω → ℝ) (b : ℝ) (t : ℝ≥0) (x : E4) (ω : Ω) :
    ℝ≥0∞ :=
  Set.indicator {x : E4 | ∀ l : ℝ≥0, l ≤ t → X l x ω - 2 * (l : ℝ) ≤ b}
    (fun x => ENNReal.ofReal ((b + 2 * (t : ℝ) - X t x ω) * Real.exp (2 * X t x ω - 2 * t))) x

/-- The event that the path at `x` has stayed below the barrier up to time `t`. -/
def barrierSurv (X : ℝ≥0 → E4 → Ω → ℝ) (b : ℝ) (t : ℝ≥0) (x : E4) : Set Ω :=
  {ω | ∀ l : ℝ≥0, l ≤ t → X l x ω - 2 * (l : ℝ) ≤ b}

/-- The distance to the barrier at time `t`. -/
def barrierGap (X : ℝ≥0 → E4 → Ω → ℝ) (b : ℝ) (t : ℝ≥0) (x : E4) (ω : Ω) : ℝ :=
  b + 2 * (t : ℝ) - X t x ω

/-- Countably many times of `[0, s]`: the end point first, then a dense sequence. -/
noncomputable def barrierTimes (s : ℝ≥0) : ℕ → ℝ≥0 := fun n =>
  Nat.casesOn n s fun m => min (TopologicalSpace.denseSeq ℝ≥0 m) s

/-- The increments after time `t`, at the times of `barrierTimes s`. -/
noncomputable def barrierIncr (X : ℝ≥0 → E4 → Ω → ℝ) (t s : ℝ≥0) (x : E4) (ω : Ω) : ℕ → ℝ :=
  fun n => X (t + barrierTimes s n) x ω - X t x ω

/-- The factor of the density after a further time `s`, as a function of the gap
`q.1` and of the increments `q.2`. -/
noncomputable def barrierFuture (s : ℝ≥0) : ℝ × (ℕ → ℝ) → ℝ≥0∞ :=
  Set.indicator {q : ℝ × (ℕ → ℝ) | ∀ n, q.2 n - 2 * (barrierTimes s n : ℝ) ≤ q.1}
    (fun q => ENNReal.ofReal ((q.1 + 2 * (s : ℝ) - q.2 0) * Real.exp (2 * q.2 0 - 2 * s)))

/-- The field up to time `t`, at all points. -/
def barrierPastMap (X : ℝ≥0 → E4 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    ({l : ℝ≥0 // l ≤ t} × E4) → ℝ := fun s => X s.1.1 s.2 ω

/-- The σ-algebra of the field up to time `t`. -/
@[instance_reducible]
def barrierPast (X : ℝ≥0 → E4 → Ω → ℝ) (t : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (barrierPastMap X t) MeasurableSpace.pi

/-! ### Times -/

lemma barrierTimes_le (s : ℝ≥0) (n : ℕ) : barrierTimes s n ≤ s := by
  cases n with
  | zero => exact le_rfl
  | succ m => exact min_le_right _ _

/-- A bound on `[0, K]` for a continuous function can be checked on countably many points. -/
lemma barrier_countable {f : ℝ≥0 → ℝ} (hf : Continuous f) (K : ℝ≥0) (c : ℝ)
    (h : ∀ n : ℕ, f (barrierTimes K n) ≤ c) : ∀ l ≤ K, f l ≤ c := by
  intro l hl
  have key : ∀ m : ℝ≥0, f (min m K) ≤ c := fun m =>
    (TopologicalSpace.denseRange_denseSeq ℝ≥0).induction_on m
      (isClosed_le (hf.comp (continuous_id.min continuous_const)) continuous_const)
      fun n => h (n + 1)
  simpa [min_eq_left hl] using key l

lemma barrier_countable_iff {f : ℝ≥0 → ℝ} (hf : Continuous f) (K : ℝ≥0) (c : ℝ) :
    (∀ l ≤ K, f l ≤ c) ↔ ∀ n : ℕ, f (barrierTimes K n) ≤ c :=
  ⟨fun h n => h _ (barrierTimes_le K n), barrier_countable hf K c⟩

lemma barrier_pathCont {X : ℝ≥0 → E4 → Ω → ℝ}
    (hXc : ∀ ω, Continuous fun p : ℝ≥0 × E4 => X p.1 p.2 ω) (x : E4) (ω : Ω) :
    Continuous fun l : ℝ≥0 => X l x ω :=
  (hXc ω).comp (continuous_id.prodMk continuous_const)

/-! ### Measurability -/

lemma barrierDens_measurable [MeasurableSpace Ω] {X : ℝ≥0 → E4 → Ω → ℝ}
    (hXc : ∀ ω, Continuous fun p : ℝ≥0 × E4 => X p.1 p.2 ω) (b : ℝ) (t : ℝ≥0)
    (hXm : ∀ l : ℝ≥0, l ≤ t → ∀ x, Measurable (X l x)) :
    Measurable fun p : E4 × Ω => barrierDens X b t p.1 p.2 := by
  have hX : ∀ l : ℝ≥0, l ≤ t → Measurable fun p : E4 × Ω => X l p.1 p.2 := fun l hl =>
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := fun x ω => X l x ω)
      (fun ω => (hXc ω).comp (continuous_const.prodMk continuous_id))
      (fun x => (hXm l hl x).stronglyMeasurable)).measurable
  set S : Set (E4 × Ω) := ⋂ n : ℕ,
    {p | X (barrierTimes t n) p.1 p.2 - 2 * (barrierTimes t n : ℝ) ≤ b} with hS
  have e : (fun p : E4 × Ω => barrierDens X b t p.1 p.2)
      = S.indicator fun p => ENNReal.ofReal
          ((b + 2 * (t : ℝ) - X t p.1 p.2) * Real.exp (2 * X t p.1 p.2 - 2 * t)) := by
    funext p
    have hiff : (∀ l : ℝ≥0, l ≤ t → X l p.1 p.2 - 2 * (l : ℝ) ≤ b) ↔ p ∈ S := by
      rw [hS, Set.mem_iInter]
      exact barrier_countable_iff (f := fun l : ℝ≥0 => X l p.1 p.2 - 2 * (l : ℝ))
        ((barrier_pathCont hXc p.1 p.2).sub (NNReal.continuous_coe.const_mul 2)) t b
    unfold barrierDens
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem]
      exact hiff.2 hp
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem]
      exact fun h => hp (hiff.1 h)
  rw [e]
  have hk := hX t le_rfl
  refine Measurable.indicator ?_ (MeasurableSet.iInter fun n => ?_)
  · exact ((measurable_const.sub hk).mul
      ((hk.const_mul 2).sub_const _).exp).ennreal_ofReal
  · exact measurableSet_le ((hX _ (barrierTimes_le _ _)).sub_const _) measurable_const

lemma barrierDens_lt_top (X : ℝ≥0 → E4 → Ω → ℝ) (b : ℝ) (t : ℝ≥0) (x : E4) (ω : Ω) :
    barrierDens X b t x ω < ∞ :=
  lt_of_le_of_lt (Set.indicator_le_self _ _ _) ENNReal.ofReal_lt_top

lemma barrier_approxMeasure (X : ℝ≥0 → E4 → Ω → ℝ) (b k : ℕ) (ω : Ω) :
    approxMeasure X b k ω = volume.withDensity fun x => barrierDens X b k x ω := by
  unfold approxMeasure
  congr 1

lemma barrierFuture_measurable (s : ℝ≥0) : Measurable (barrierFuture s) := by
  have h0 : Measurable fun q : ℝ × (ℕ → ℝ) => q.2 0 :=
    (measurable_pi_apply 0).comp measurable_snd
  refine Measurable.indicator
    (((measurable_fst.add_const _).sub h0).mul
      ((h0.const_mul 2).sub_const _).exp).ennreal_ofReal ?_
  rw [show {q : ℝ × (ℕ → ℝ) | ∀ n, q.2 n - 2 * (barrierTimes s n : ℝ) ≤ q.1}
    = ⋂ n, {q : ℝ × (ℕ → ℝ) | q.2 n - 2 * (barrierTimes s n : ℝ) ≤ q.1} by ext; simp]
  exact MeasurableSet.iInter fun n =>
    measurableSet_le (((measurable_pi_apply n).comp measurable_snd).sub_const _)
      measurable_fst

lemma barrier_past_meas (X : ℝ≥0 → E4 → Ω → ℝ) {t l : ℝ≥0} (hl : l ≤ t) (x : E4) :
    Measurable[barrierPast X t] (X l x) :=
  (measurable_pi_apply (⟨⟨l, hl⟩, x⟩ : {l : ℝ≥0 // l ≤ t} × E4)).comp
    (comap_measurable (barrierPastMap X t))

lemma barrier_past_mono (X : ℝ≥0 → E4 → Ω → ℝ) {t t' : ℝ≥0} (h : t ≤ t') :
    barrierPast X t ≤ barrierPast X t' := by
  refine Measurable.comap_le ?_
  refine @Measurable.of_eval _ _ _ (barrierPast X t') _ _ fun s => ?_
  exact barrier_past_meas X (s.1.2.trans h) s.2

lemma barrier_pastMap_measurable [MeasurableSpace Ω] {X : ℝ≥0 → E4 → Ω → ℝ}
    (hXm : ∀ l x, Measurable (X l x)) (t : ℝ≥0) : Measurable (barrierPastMap X t) :=
  Measurable.of_eval fun _ => hXm _ _

lemma barrier_past_le [mΩ : MeasurableSpace Ω] {X : ℝ≥0 → E4 → Ω → ℝ}
    (hXm : ∀ l x, Measurable (X l x)) (t : ℝ≥0) : barrierPast X t ≤ mΩ :=
  (barrier_pastMap_measurable hXm t).comap_le

lemma barrier_surv_meas {X : ℝ≥0 → E4 → Ω → ℝ}
    (hXc : ∀ ω, Continuous fun p : ℝ≥0 × E4 => X p.1 p.2 ω) (b : ℝ) (t : ℝ≥0) (x : E4) :
    MeasurableSet[barrierPast X t] (barrierSurv X b t x) := by
  have e : barrierSurv X b t x = ⋂ n : ℕ,
      {ω | X (barrierTimes t n) x ω - 2 * (barrierTimes t n : ℝ) ≤ b} := by
    ext ω
    rw [Set.mem_iInter]
    exact barrier_countable_iff (f := fun l : ℝ≥0 => X l x ω - 2 * (l : ℝ))
      ((barrier_pathCont hXc x ω).sub (NNReal.continuous_coe.const_mul 2)) t b
  rw [e]
  exact MeasurableSet.iInter fun n =>
    measurableSet_le ((barrier_past_meas X (barrierTimes_le t n) x).sub_const _) measurable_const

lemma barrier_gap_meas (X : ℝ≥0 → E4 → Ω → ℝ) (b : ℝ) (t : ℝ≥0) (x : E4) :
    Measurable[barrierPast X t] (barrierGap X b t x) :=
  measurable_const.sub (barrier_past_meas X le_rfl x)

/-! ### The density at times `t` and `t + s` -/

lemma barrier_gap_nonneg {X : ℝ≥0 → E4 → Ω → ℝ} {b : ℝ} {t : ℝ≥0} {x : E4} {ω : Ω}
    (h : ω ∈ barrierSurv X b t x) : 0 ≤ barrierGap X b t x ω := by
  have h' := h t le_rfl
  unfold barrierGap
  linarith

lemma barrierDens_now (X : ℝ≥0 → E4 → Ω → ℝ) (b : ℝ) (t : ℝ≥0) (x : E4) (ω : Ω) :
    barrierDens X b t x ω
      = (barrierSurv X b t x).indicator
          (fun ω => ENNReal.ofReal (Real.exp (2 * X t x ω - 2 * t))) ω
        * ENNReal.ofReal (barrierGap X b t x ω) := by
  by_cases h : ω ∈ barrierSurv X b t x
  · have hx : x ∈ {x : E4 | ∀ l : ℝ≥0, l ≤ t → X l x ω - 2 * (l : ℝ) ≤ b} := h
    rw [barrierDens, Set.indicator_of_mem hx, Set.indicator_of_mem h, mul_comm]
    exact ENNReal.ofReal_mul (Real.exp_pos _).le
  · have hx : x ∉ {x : E4 | ∀ l : ℝ≥0, l ≤ t → X l x ω - 2 * (l : ℝ) ≤ b} := h
    rw [barrierDens, Set.indicator_of_notMem hx, Set.indicator_of_notMem h, zero_mul]

lemma barrierDens_later {X : ℝ≥0 → E4 → Ω → ℝ}
    (hXc : ∀ ω, Continuous fun p : ℝ≥0 × E4 => X p.1 p.2 ω) (b : ℝ) (t s : ℝ≥0) (x : E4)
    (ω : Ω) :
    barrierDens X b (t + s) x ω
      = (barrierSurv X b t x).indicator
          (fun ω => ENNReal.ofReal (Real.exp (2 * X t x ω - 2 * t))) ω
        * barrierFuture s (barrierGap X b t x ω, barrierIncr X t s x ω) := by
  have hiff : (∀ l : ℝ≥0, l ≤ t + s → X l x ω - 2 * (l : ℝ) ≤ b)
      ↔ ω ∈ barrierSurv X b t x ∧ ∀ n, barrierIncr X t s x ω n
          - 2 * (barrierTimes s n : ℝ) ≤ barrierGap X b t x ω := by
    constructor
    · intro h
      refine ⟨fun l hl => h l (hl.trans (le_add_of_nonneg_right zero_le)), fun n => ?_⟩
      have h' := h (t + barrierTimes s n) (add_le_add le_rfl (barrierTimes_le s n))
      rw [NNReal.coe_add] at h'
      unfold barrierIncr barrierGap
      linarith
    · rintro ⟨hS, hn⟩ l hl
      rcases le_total l t with hlt | hlt
      · exact hS l hlt
      have hs1 : l - t ≤ s := tsub_le_iff_left.2 hl
      have hcont : Continuous fun u : ℝ≥0 => X (t + u) x ω - X t x ω - 2 * (u : ℝ) :=
        (((barrier_pathCont hXc x ω).comp (continuous_const.add continuous_id)).sub
          continuous_const).sub (NNReal.continuous_coe.const_mul 2)
      have hfut := barrier_countable hcont s (barrierGap X b t x ω) hn _ hs1
      have el : t + (l - t) = l := add_tsub_cancel_of_le hlt
      have er : ((l - t : ℝ≥0) : ℝ) = (l : ℝ) - (t : ℝ) := NNReal.coe_sub hlt
      simp only [barrierGap, el, er] at hfut
      linarith
  by_cases hall : ω ∈ barrierSurv X b t x ∧ ∀ n, barrierIncr X t s x ω n
      - 2 * (barrierTimes s n : ℝ) ≤ barrierGap X b t x ω
  · have hx : x ∈ {x : E4 | ∀ l : ℝ≥0, l ≤ t + s → X l x ω - 2 * (l : ℝ) ≤ b} := hiff.2 hall
    rw [barrierDens, Set.indicator_of_mem hx, Set.indicator_of_mem hall.1, barrierFuture,
      Set.indicator_of_mem (show (barrierGap X b t x ω, barrierIncr X t s x ω) ∈
        {q : ℝ × (ℕ → ℝ) | ∀ n, q.2 n - 2 * (barrierTimes s n : ℝ) ≤ q.1} from hall.2),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    have h0 : barrierIncr X t s x ω 0 = X (t + s) x ω - X t x ω := rfl
    have he : Real.exp (2 * X (t + s) x ω - 2 * ((t + s : ℝ≥0) : ℝ))
        = Real.exp (2 * X t x ω - 2 * t) * Real.exp (2 * barrierIncr X t s x ω 0 - 2 * s) := by
      rw [← Real.exp_add, h0, NNReal.coe_add]
      congr 1
      ring
    dsimp only
    rw [he, h0, barrierGap, NNReal.coe_add]
    ring
  · have hx : x ∉ {x : E4 | ∀ l : ℝ≥0, l ≤ t + s → X l x ω - 2 * (l : ℝ) ≤ b} :=
      fun h => hall (hiff.1 h)
    rw [barrierDens, Set.indicator_of_notMem hx]
    by_cases hS : ω ∈ barrierSurv X b t x
    · rw [barrierFuture, Set.indicator_of_notMem
        (show (barrierGap X b t x ω, barrierIncr X t s x ω) ∉
          {q : ℝ × (ℕ → ℝ) | ∀ n, q.2 n - 2 * (barrierTimes s n : ℝ) ≤ q.1}
          from fun h => hall ⟨hS, h⟩), mul_zero]
    · rw [Set.indicator_of_notMem hS, zero_mul]

/-! ### Independent variables -/

/-- For independent `Y` and `Z` the variable `Z` can be integrated first. -/
lemma barrier_lintegral_indep {β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [MeasurableSpace γ] (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → β} {Z : Ω → γ}
    (hY : Measurable Y) (hZ : Measurable Z) (h : IndepFun Y Z P) {Φ : β × γ → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (Y ω, Z ω) ∂P = ∫⁻ ω, ∫⁻ ω', Φ (Y ω, Z ω') ∂P ∂P := by
  have hm := (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable).1 h
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  rw [← lintegral_map hΦ (hY.prodMk hZ), hm, lintegral_prod _ hΦ.aemeasurable,
    lintegral_map hΦ.lintegral_prod_right' hY]
  exact lintegral_congr fun ω => lintegral_map (hΦ.comp measurable_prodMk_left) hZ

/-! ### The mean over the future -/

/-- `∫_0^∞ r · (killed density at time `v`) dr = d` at `v = 1`. -/
lemma barrier_killedMean (s : ℝ≥0) (hs : s ≠ 0) (d : ℝ) :
    IntegrableOn (fun r => r * killedDensity s d r) (Set.Ioi 0) ∧
      ∫ r in Set.Ioi 0, r * killedDensity s d r = d := by
  have hint : ∀ μ : ℝ, Integrable fun r => gaussianPDFReal μ s r * r := by
    intro μ
    have h : Integrable (fun r : ℝ => r) (gaussianReal μ s) :=
      (memLp_id_gaussianReal 1).integrable le_rfl
    rw [gaussianReal_of_var_ne_zero μ hs,
      integrable_withDensity_iff (measurable_gaussianPDF μ s)
        (Eventually.of_forall fun _ => gaussianPDF_lt_top)] at h
    refine h.congr (Eventually.of_forall fun r => ?_)
    simp only [toReal_gaussianPDF, mul_comm]
  have hmean : ∫ r, gaussianPDFReal d s r * r = d := by
    have h := integral_gaussianReal_eq_integral_smul (μ := d) (v := s) (f := fun r : ℝ => r) hs
    rw [integral_id_gaussianReal] at h
    simpa [smul_eq_mul] using h.symm
  have hk : ∀ r, r * killedDensity s d r
      = gaussianPDFReal d s r * r - gaussianPDFReal (-d) s r * r := by
    intro r
    have e1 : (d - r) ^ 2 = (r - d) ^ 2 := by ring
    have e2 : (d + r) ^ 2 = (r - -d) ^ 2 := by ring
    simp only [killedDensity, gaussianPDFReal, e1, e2]
    ring
  have hsym : ∀ r, gaussianPDFReal (-d) s (-r) = gaussianPDFReal d s r := by
    intro r
    have e : (-r - -d) ^ 2 = (r - d) ^ 2 := by ring
    simp only [gaussianPDFReal, e]
  have hflip : ∫ r in Set.Ioi 0, gaussianPDFReal (-d) s r * r
      = -∫ r in Set.Iic 0, gaussianPDFReal d s r * r := by
    have h := integral_comp_neg_Iic (0 : ℝ) fun r => gaussianPDFReal (-d) s r * r
    rw [neg_zero] at h
    rw [← h, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp only [hsym]
    ring
  refine ⟨?_, ?_⟩
  · simp_rw [hk]
    exact ((hint d).sub (hint (-d))).integrableOn
  · simp_rw [hk]
    rw [integral_sub (hint d).integrableOn (hint (-d)).integrableOn, hflip, sub_neg_eq_add,
      add_comm, intervalIntegral.integral_Iic_add_Ioi (hint d).integrableOn (hint d).integrableOn,
      hmean]

/-- The mean of the future factor is the gap. -/
lemma barrier_future_mean (h1 : P03_killed) (h3 : P08_tilt) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hBM : IsBrownianReal W P)
    (hWm : ∀ s, Measurable (W s)) (hWc : ∀ ω, Continuous fun s => W s ω) (s : ℝ≥0) (d : ℝ)
    (hd : 0 ≤ d) :
    ∫⁻ ω, barrierFuture s (d, fun n => W (barrierTimes s n) ω) ∂P = ENNReal.ofReal d := by
  have hWg : IsGaussianProcess W P := hBM.toIsPreBrownianReal.isGaussianProcess
  have hW0 : ∀ u, ∫ ω, W u ω ∂P = 0 := fun u => hBM.toIsPreBrownianReal.integral_eval u
  have hWcov : ∀ u v, cov[W u, W v; P] = ((min u v : ℝ≥0) : ℝ) := fun u v =>
    hBM.toIsPreBrownianReal.covariance_eval u v
  have hset : ∀ (d : ℝ) (ω : Ω), (d, fun n => W (barrierTimes s n) ω) ∈
        {q : ℝ × (ℕ → ℝ) | ∀ n, q.2 n - 2 * (barrierTimes s n : ℝ) ≤ q.1}
      ↔ ∀ n, W (barrierTimes s n) ω - 2 * (barrierTimes s n : ℝ) ≤ d := fun _ _ => Iff.rfl
  rcases eq_or_ne s 0 with hs | hs
  · have h00 : ∀ᵐ ω ∂P, W 0 ω = 0 := hBM.toIsPreBrownianReal.eval_zero_ae_eq_zero
    have e : ∀ᵐ ω ∂P, barrierFuture s (d, fun n => W (barrierTimes s n) ω)
        = ENNReal.ofReal d := by
      filter_upwards [h00] with ω hω
      have ht : ∀ n, barrierTimes s n = 0 := fun n =>
        le_antisymm ((barrierTimes_le s n).trans hs.le) zero_le
      rw [barrierFuture, Set.indicator_of_mem]
      · have h0 : W (barrierTimes s 0) ω = 0 := by rw [ht, hω]
        dsimp only
        rw [h0, hs]
        simp
      · rw [hset]
        intro n
        simp only [ht, hω, NNReal.coe_zero, mul_zero, sub_zero]
        exact hd
    rw [lintegral_congr_ae e, lintegral_const, measure_univ, mul_one]
  have hpos : ∀ d : ℝ, 0 < d → ∫⁻ ω, barrierFuture s (d, fun n => W (barrierTimes s n) ω) ∂P
      = ENNReal.ofReal d := by
    intro d hd
    set c := barrierTimes s with hc
    have hc0 : c 0 = s := rfl
    have hc1 : ∀ n, c n ≤ s := barrierTimes_le s
    set G : (ℕ → ℝ) → ℝ≥0∞ :=
      Set.indicator {z : ℕ → ℝ | ∀ n, z n - 2 * (c n : ℝ) ≤ d}
        (fun z => ENNReal.ofReal (d + 2 * (s : ℝ) - z 0)) with hGdef
    have hGm : Measurable G := by
      refine Measurable.indicator
        ((measurable_const.sub (measurable_pi_apply 0)).ennreal_ofReal) ?_
      rw [show {z : ℕ → ℝ | ∀ n, z n - 2 * (c n : ℝ) ≤ d}
        = ⋂ n, {z : ℕ → ℝ | z n - 2 * (c n : ℝ) ≤ d} by ext; simp]
      exact MeasurableSet.iInter fun n =>
        measurableSet_le ((measurable_pi_apply n).sub_const _) measurable_const
    have hYg : IsGaussianProcess (fun n => W (c n)) P := by
      classical
      refine hWg.of_isGaussianProcess fun n => ?_
      exact ⟨{c n}, ContinuousLinearMap.proj (R := ℝ) ⟨c n, Finset.mem_singleton_self _⟩,
        fun ω => rfl⟩
    have hvar : variance (W (c 0)) P = (s : ℝ) := by
      rw [← covariance_self (hWm _).aemeasurable, hWcov, min_self, hc0]
    have hsplit : ∀ ω, barrierFuture s (d, fun n => W (c n) ω) = G (fun n => W (c n) ω) *
        ENNReal.ofReal (Real.exp (2 * W (c 0) ω - 2 ^ 2 * variance (W (c 0)) P / 2)) := by
      intro ω
      have e : (2 : ℝ) * W (c 0) ω - 2 ^ 2 * variance (W (c 0)) P / 2
          = 2 * W (c 0) ω - 2 * s := by rw [hvar]; ring
      rw [e, barrierFuture, hGdef]
      by_cases h : ∀ n, W (c n) ω - 2 * (c n : ℝ) ≤ d
      · rw [Set.indicator_of_mem ((hset d ω).2 h),
          Set.indicator_of_mem (show (fun n => W (c n) ω) ∈ {z : ℕ → ℝ |
            ∀ n, z n - 2 * (c n : ℝ) ≤ d} from h),
          ENNReal.ofReal_mul' (Real.exp_pos _).le]
      · rw [Set.indicator_of_notMem (mt (hset d ω).1 h),
          Set.indicator_of_notMem (show (fun n => W (c n) ω) ∉ {z : ℕ → ℝ |
            ∀ n, z n - 2 * (c n : ℝ) ≤ d} from h), zero_mul]
    have htilt := h3 Ω P ℕ (fun n => W (c n)) hYg (fun n => hWm _) (fun n => hW0 _) 0 2 G hGm
    rw [lintegral_congr hsplit, htilt]
    set E : Set Ω := {ω | ∀ u ≤ s, W u ω ≤ d} with hE
    have hEiff : ∀ ω, (∀ n, W (c n) ω ≤ d) ↔ ω ∈ E := fun ω =>
      (barrier_countable_iff (hWc ω) s d).symm
    have hEm : MeasurableSet E := by
      have : E = ⋂ n, {ω | W (c n) ω ≤ d} := by
        ext ω
        rw [Set.mem_iInter]
        exact (hEiff ω).symm
      rw [this]
      exact MeasurableSet.iInter fun n => measurableSet_le (hWm _) measurable_const
    have hshift : ∀ ω, G (fun n => W (c n) ω + 2 * cov[W (c n), W (c 0); P])
        = E.indicator (fun ω => ENNReal.ofReal (d - W s ω)) ω := by
      intro ω
      have e : ∀ n, W (c n) ω + 2 * cov[W (c n), W (c 0); P] = W (c n) ω + 2 * (c n : ℝ) := by
        intro n
        rw [hWcov, hc0, min_eq_left (hc1 n)]
      have hiff : (∀ n, W (c n) ω + 2 * (c n : ℝ) - 2 * (c n : ℝ) ≤ d) ↔ ω ∈ E := by
        simp only [add_sub_cancel_right]
        exact hEiff ω
      simp only [e]
      by_cases h : ω ∈ E
      · rw [Set.indicator_of_mem h, hGdef,
          Set.indicator_of_mem (show (fun n => W (c n) ω + 2 * (c n : ℝ)) ∈ {z : ℕ → ℝ |
            ∀ n, z n - 2 * (c n : ℝ) ≤ d} from hiff.2 h)]
        congr 1
        simp only [hc0]
        ring
      · rw [Set.indicator_of_notMem h, hGdef,
          Set.indicator_of_notMem (show (fun n => W (c n) ω + 2 * (c n : ℝ)) ∉ {z : ℕ → ℝ |
            ∀ n, z n - 2 * (c n : ℝ) ≤ d} from fun h' => h (hiff.1 h'))]
    rw [lintegral_congr hshift, lintegral_indicator hEm]
    have hkill := h1 Ω P W hBM 0 d s hd (pos_of_ne_zero hs) (fun r => ENNReal.ofReal r)
      ENNReal.measurable_ofReal
    simp only [zero_mul, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, Real.exp_zero, one_mul] at hkill
    rw [hE, hkill]
    have hkd : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ killedDensity s d r := by
      intro r hr
      have hr0 : 0 < r := hr
      unfold killedDensity
      refine mul_nonneg (by positivity) (sub_nonneg.2 (Real.exp_le_exp.2 ?_))
      have h : (d - r) ^ 2 ≤ (d + r) ^ 2 := by nlinarith [mul_pos hd hr0]
      exact div_le_div_of_nonneg_right (neg_le_neg h) (by positivity)
    have hm := barrier_killedMean s hs d
    have e : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (killedDensity s d r) * ENNReal.ofReal r
        = ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * killedDensity s d r) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [← ENNReal.ofReal_mul (hkd r hr), mul_comm]
    rw [e, ← ofReal_integral_eq_lintegral_ofReal hm.1
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr =>
        mul_nonneg (le_of_lt hr) (hkd r hr))), hm.2]
  rcases hd.eq_or_lt with h0 | h0
  swap
  · exact hpos d h0
  subst h0
  rw [ENNReal.ofReal_zero]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  rw [zero_add, ← ENNReal.ofReal_coe_nnreal, ← hpos ε (NNReal.coe_pos.2 hε)]
  refine lintegral_mono fun ω => ?_
  by_cases h : ∀ n, W (barrierTimes s n) ω - 2 * (barrierTimes s n : ℝ) ≤ 0
  · have h' : ∀ n, W (barrierTimes s n) ω - 2 * (barrierTimes s n : ℝ) ≤ (ε : ℝ) := fun n =>
      (h n).trans ε.coe_nonneg
    rw [barrierFuture, Set.indicator_of_mem ((hset 0 ω).2 h),
      Set.indicator_of_mem ((hset ε ω).2 h')]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have := ε.coe_nonneg
    dsimp only
    linarith
  · rw [barrierFuture, Set.indicator_of_notMem (mt (hset 0 ω).1 h)]
    exact zero_le

/-! ### The field -/

section Field

variable [MeasurableSpace Ω] {χ : ℝ → ℝ} {P : Measure Ω} {X : ℝ≥0 → E4 → Ω → ℝ}

lemma barrier_memLp (hX : IsScaleField χ P X) (l : ℝ≥0) (x : E4) : MemLp (X l x) 2 P :=
  (hX.gaussian.hasGaussianLaw_eval (l, x)).memLp_two

lemma barrier_cov (hX : IsScaleField χ P X) (l : ℝ≥0) (y : E4) (m : ℝ≥0) (z : E4) :
    cov[X l y, X m z; P]
      = ∫ r in (0 : ℝ)..(min l m : ℝ≥0), kappa χ (Real.exp r • (y - z)) := by
  rw [← hX.covariance l y m z, covariance, hX.centred, hX.centred]
  simp

lemma barrier_cov_same (hX : IsScaleField χ P X) (hκ0 : kappa χ 0 = 1) (l m : ℝ≥0) (x : E4) :
    cov[X l x, X m x; P] = ((min l m : ℝ≥0) : ℝ) := by
  rw [barrier_cov hX]
  simp [hκ0]

/-- The increments after time `t` at one point form a Brownian motion. -/
lemma barrier_brownian [IsProbabilityMeasure P] (hX : IsScaleField χ P X)
    (hκ0 : kappa χ 0 = 1) (t : ℝ≥0) (x : E4) :
    IsBrownianReal (fun s ω => X (t + s) x ω - X t x ω) P := by
  set W : ℝ≥0 → Ω → ℝ := fun s ω => X (t + s) x ω - X t x ω with hW
  have hL2 := barrier_memLp hX
  have hWg : IsGaussianProcess W P := by
    classical
    refine hX.gaussian.of_isGaussianProcess fun s => ?_
    exact ⟨{(t + s, x), (t, x)},
      ContinuousLinearMap.proj (R := ℝ) ⟨_, Finset.mem_insert_self _ _⟩
        - ContinuousLinearMap.proj (R := ℝ)
          ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, fun ω => rfl⟩
  have hW0 : ∀ s, ∫ ω, W s ω ∂P = 0 := by
    intro s
    simp only [hW]
    rw [integral_sub ((hL2 _ _).integrable one_le_two) ((hL2 _ _).integrable one_le_two),
      hX.centred, hX.centred, sub_zero]
  have hWcov : ∀ s u, cov[W s, W u; P] = ((min s u : ℝ≥0) : ℝ) := by
    intro s u
    have e : ∀ v, W v = X (t + v) x - X t x := fun v => rfl
    have h := barrier_cov_same hX hκ0
    rw [e s, e u, covariance_sub_left (hL2 _ _) (hL2 _ _) ((hL2 _ _).sub (hL2 _ _)),
      covariance_sub_right (hL2 _ _) (hL2 _ _) (hL2 _ _),
      covariance_sub_right (hL2 _ _) (hL2 _ _) (hL2 _ _), h, h, h, h,
      min_add_add_left, min_eq_right (le_add_of_nonneg_right (zero_le : 0 ≤ s)),
      min_eq_left (le_add_of_nonneg_right (zero_le : 0 ≤ u)), min_self, NNReal.coe_add]
    ring
  exact
    { toIsPreBrownianReal := hWg.isPreBrownianReal_of_covariance hW0 fun s u hsu => by
        rw [hWcov, min_eq_left hsu]
      cont := Eventually.of_forall fun ω =>
        ((barrier_pathCont hX.continuous x ω).comp (continuous_const.add continuous_id)).sub
          continuous_const }

lemma barrierIncr_measurable (hX : IsScaleField χ P X) (t s : ℝ≥0) (x : E4) :
    Measurable (barrierIncr X t s x) :=
  Measurable.of_eval fun _ => (hX.measurable _ _).sub (hX.measurable _ _)

/-- The increments after time `t` at two points are independent of the past. -/
lemma barrier_indep_past [IsProbabilityMeasure P] (hX : IsScaleField χ P X) (t s : ℝ≥0)
    (x y : E4) :
    IndepFun (barrierPastMap X t)
      (fun ω => (barrierIncr X t s x ω, barrierIncr X t s y ω)) P := by
  have hL2 := barrier_memLp hX
  set V : (ℕ ⊕ ℕ) → Ω → ℝ := Sum.elim (fun n ω => barrierIncr X t s x ω n)
    (fun n ω => barrierIncr X t s y ω n) with hV
  have hVe : ∀ n : ℕ ⊕ ℕ, ∃ (z : E4) (c : ℝ≥0), V n = X (t + c) z - X t z := by
    rintro (n | n)
    · exact ⟨x, barrierTimes s n, rfl⟩
    · exact ⟨y, barrierTimes s n, rfl⟩
  have h : IndepFun (barrierPastMap X t) (fun ω n => V n ω) P := by
    refine IsGaussianProcess.indepFun_of_covariance_eq_zero
      (X := fun (p : {l : ℝ≥0 // l ≤ t} × E4) => X p.1.1 p.2) (Y := V) ?_
      (fun p => (hX.measurable _ _).aemeasurable) (fun n => ?_) fun p n => ?_
    · classical
      refine hX.gaussian.of_isGaussianProcess fun p => ?_
      rcases p with p | n
      · exact ⟨{(p.1.1, p.2)},
          ContinuousLinearMap.proj (R := ℝ) ⟨(p.1.1, p.2), Finset.mem_singleton_self _⟩,
          fun ω => rfl⟩
      · have key : ∀ (z : E4) (c : ℝ≥0), ∃ I : Finset (ℝ≥0 × E4),
            ∃ L : (I → ℝ) →L[ℝ] ℝ, ∀ ω,
              X (t + c) z ω - X t z ω = L (I.restrict fun q : ℝ≥0 × E4 => X q.1 q.2 ω) :=
          fun z c => ⟨{(t + c, z), (t, z)},
            ContinuousLinearMap.proj (R := ℝ) ⟨_, Finset.mem_insert_self _ _⟩
              - ContinuousLinearMap.proj (R := ℝ)
                ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, fun ω => rfl⟩
        rcases n with n | n
        · exact key x (barrierTimes s n)
        · exact key y (barrierTimes s n)
    · obtain ⟨z, c, e⟩ := hVe n
      rw [e]
      exact ((hX.measurable _ _).sub (hX.measurable _ _)).aemeasurable
    · obtain ⟨z, c, e⟩ := hVe n
      rw [e, covariance_sub_right (hL2 _ _) (hL2 _ _) (hL2 _ _), barrier_cov hX,
        barrier_cov hX, min_eq_left (p.1.2.trans (le_add_of_nonneg_right zero_le)),
        min_eq_left p.1.2, sub_self]
  have hm : Measurable fun v : (ℕ ⊕ ℕ) → ℝ =>
      ((fun n => v (Sum.inl n)), (fun n => v (Sum.inr n))) :=
    (Measurable.of_eval fun n => measurable_pi_apply _).prodMk
      (Measurable.of_eval fun n => measurable_pi_apply _)
  exact h.comp measurable_id hm

end Field

end D4
