import PairedD1.Common.ModelMeasure
import PairedD1.Variance.Compare

/-!
`hyperuniformity:le:rough` (line 1620): every step of the martingale decomposition costs at most
`C m Log ^ 2`. The current interval is compared with an independent sample while the inputs and
outputs of the remaining part are shifted (lines 1621 to 1652).
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity
open scoped Topology ENNReal NNReal

namespace ArwHyper.Variance

/-! ### Regular maps and the supremum of the right response -/

/-- The data agree with the map at rational inputs, and the map is continuous from below. -/
def RoughPiece_reg (d : MapData) : Prop :=
  (∀ a c : ℚ, d.ev a c = d (a, c)) ∧
    ∀ a c : ℝ, Tendsto (fun p : ℝ × ℝ => d.ev p.1 p.2) (𝓝[Set.Iio a ×ˢ Set.Iio c] (a, c))
      (𝓝 (d.ev a c))

theorem RoughPiece_ae_reg {μ : ℚ → Measure MapData} (h : Laws μ) {l : ℚ} (hl : 0 < l) :
    ∀ᵐ d ∂μ l, RoughPiece_reg d :=
  (h.version l hl).and (h.fromBelow l hl)

/-- The supremum of the right response over the rational inputs in `[-2, 2] ^ 2`. -/
noncomputable def RoughPiece_sup (d : MapData) : ℝ≥0∞ :=
  ⨆ q : ℚ × ℚ, ⨆ _ : |(q.1 : ℝ)| ≤ 2 ∧ |(q.2 : ℝ)| ≤ 2, ‖(d q).2‖ₑ

theorem RoughPiece_sup_meas : Measurable RoughPiece_sup :=
  Measurable.iSup fun q => Measurable.iSup fun _ => ((measurable_pi_apply q).snd).enorm

theorem RoughPiece_below (hb : BelowStmt) (a c : ℝ) :
    Tendsto (fun n => (((below a n : ℝ)), ((below c n : ℝ)))) atTop
      (𝓝[Set.Iio a ×ˢ Set.Iio c] (a, c)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(hb a).2.2.prodMk_nhds (hb c).2.2, ?_⟩
  exact Eventually.of_forall fun n => ⟨(hb a).1 n, (hb c).1 n⟩

theorem RoughPiece_ev_le (hb : BelowStmt) {d : MapData} (hd : RoughPiece_reg d) {a c : ℝ}
    (ha : |a| ≤ 1) (hc : |c| ≤ 1) : ‖(d.ev a c).2‖ₑ ≤ RoughPiece_sup d := by
  have h1 := ((hd.2 a c).comp (RoughPiece_below hb a c)).snd_nhds.enorm
  have h2 : ∀ x : ℝ, |x| ≤ 1 → ∀ᶠ n in atTop, |(below x n : ℝ)| ≤ 2 := by
    intro x hx
    have hx' := abs_le.mp hx
    filter_upwards [(hb x).2.2.eventually (eventually_gt_nhds (show x - 1 < x by linarith))]
      with n hn
    have h3 := (hb x).1 n
    rw [abs_le]
    constructor <;> linarith [hx'.1, hx'.2]
  refine le_of_tendsto h1 ?_
  filter_upwards [h2 a ha, h2 c hc] with n hn1 hn2
  have e := hd.1 (below a n) (below c n)
  simp only [Function.comp_apply]
  rw [e]
  exact le_iSup₂ (f := fun (q : ℚ × ℚ) (_ : |(q.1 : ℝ)| ≤ 2 ∧ |(q.2 : ℝ)| ≤ 2) => ‖(d q).2‖ₑ)
    (below a n, below c n) ⟨hn1, hn2⟩

/-! ### The fourth moment of the supremum -/

/-- A variable with an exponential tail above a linear level has a finite fourth moment. -/
theorem RoughPiece_fourth {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (U : α → ℝ≥0∞) (hU : Measurable U) (A B C : ℝ) (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 < C)
    (htail : ∀ n : ℕ, ν {x | ENNReal.ofReal (A + B * (n + 1)) < U x}
      ≤ ENNReal.ofReal (C * Real.exp (-((n : ℝ) + 1)))) :
    ∫⁻ x, U x ^ 4 ∂ν ≠ ⊤ := by
  set h : ℕ → ℝ := fun n => A + B * (n + 1) with hh
  have hfin : ∀ᵐ x ∂ν, U x ≠ ⊤ := by
    have h0 : ν {x | U x = ⊤} = 0 := by
      have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C * Real.exp (-((n : ℝ) + 1)))) atTop
          (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => C * Real.exp (-((n : ℝ) + 1))) atTop (𝓝 (C * 0)) := by
          refine tendsto_const_nhds.mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
          exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        rw [mul_zero] at h1
        simpa using ENNReal.tendsto_ofReal h1
      refine le_antisymm (ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)) bot_le
      refine le_trans (measure_mono fun x hx => ?_) (htail n)
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [hx]
      exact ENNReal.ofReal_lt_top
    exact ae_iff.mpr (by simpa using h0)
  have hpt : ∀ᵐ x ∂ν, U x ^ 4 ≤ ENNReal.ofReal (h 0) ^ 4
      + ∑' n : ℕ, {y | ENNReal.ofReal (h n) < U y}.indicator
        (fun _ => ENNReal.ofReal (h (n + 1)) ^ 4) x := by
    filter_upwards [hfin] with x hx
    rcases le_or_gt (U x) (ENNReal.ofReal (h 0)) with h0 | h0
    · exact le_trans (pow_le_pow_left' h0 4) le_self_add
    have hex : ∃ n : ℕ, U x ≤ ENNReal.ofReal (h n) := by
      obtain ⟨n, hn⟩ := exists_nat_ge ((U x).toReal / B)
      refine ⟨n, ?_⟩
      rw [← ENNReal.ofReal_toReal hx]
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_iff₀ hB] at hn
      simp only [hh]
      nlinarith
    classical
    have hN := Nat.find_spec hex
    have hN0 : Nat.find hex ≠ 0 := fun h' => by
      rw [h'] at hN
      exact absurd (lt_of_lt_of_le h0 hN) (lt_irrefl _)
    obtain ⟨N, hN'⟩ := Nat.exists_eq_succ_of_ne_zero hN0
    have hlt : ENNReal.ofReal (h N) < U x :=
      lt_of_not_ge (Nat.find_min hex (by omega : N < Nat.find hex))
    rw [hN'] at hN
    refine le_trans (pow_le_pow_left' hN 4) (le_trans ?_ le_add_self)
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum N)
    rw [Set.indicator_of_mem (show x ∈ {y | ENNReal.ofReal (h N) < U y} from hlt)]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hpt)
  have hmeas : ∀ n : ℕ, Measurable ({y | ENNReal.ofReal (h n) < U y}.indicator
      (fun _ => ENNReal.ofReal (h (n + 1)) ^ 4)) := fun n =>
    measurable_const.indicator (measurableSet_lt measurable_const hU)
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum fun n => (hmeas n).aemeasurable]
  refine ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top ENNReal.ofReal_ne_top, ?_⟩
  have hsum : Summable fun n : ℕ => (A + 2 * B) ^ 4 * C * (((n + 1 : ℕ) : ℝ) ^ 4
      * Real.exp (-1 * ((n + 1 : ℕ) : ℝ))) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul 4 one_pos)).mul_left _
  refine ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n => ?_)
  rw [lintegral_indicator_const (measurableSet_lt measurable_const hU)]
  have h1 : (0 : ℝ) ≤ h (n + 1) := by
    simp only [hh]
    positivity
  refine le_trans (mul_le_mul_right (htail n) _) ?_
  rw [← ENNReal.ofReal_pow h1, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h2 : h (n + 1) ≤ (A + 2 * B) * ((n + 1 : ℕ) : ℝ) := by
    simp only [hh]
    push_cast
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [mul_nonneg hA this, mul_nonneg hB.le this]
  have h3 := pow_le_pow_left₀ h1 h2 4
  have h4 : Real.exp (-1 * ((n + 1 : ℕ) : ℝ)) = Real.exp (-((n : ℝ) + 1)) := by
    push_cast
    ring_nf
  rw [h4]
  calc h (n + 1) ^ 4 * (C * Real.exp (-((n : ℝ) + 1)))
      ≤ ((A + 2 * B) * ((n + 1 : ℕ) : ℝ)) ^ 4 * (C * Real.exp (-((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = (A + 2 * B) ^ 4 * C * (((n + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-((n : ℝ) + 1))) := by ring

/-- The supremum of the whole map has a finite fourth moment (from the box bound). -/
theorem RoughPiece_moment {μ : ℚ → Measure MapData} (h1 : Laws μ) (h2 : LawPaths μ) (T : ℚ)
    (hT : 0 < T) : ∫⁻ d, RoughPiece_sup d ^ 4 ∂μ T ≠ ⊤ := by
  have := h1.prob T hT
  obtain ⟨C0, hC0, hbox⟩ := h2.box
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  set L0 : ℝ := Real.log (2 + 4 / (T : ℝ) ^ (3 / 2 : ℝ)) with hL0
  have hT32 : 0 < (T : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hTr _
  have hL00 : 0 ≤ L0 := by
    apply Real.log_nonneg
    have : 0 ≤ 4 / (T : ℝ) ^ (3 / 2 : ℝ) := by positivity
    linarith
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTr
  refine RoughPiece_fourth (μ T) _ RoughPiece_sup_meas (C0 * Real.sqrt T * L0 + 4 / T)
    (C0 * Real.sqrt T) C0 (by positivity) (by positivity) hC0 fun n => ?_
  have hu : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  refine le_trans (measure_mono_ae ?_) (hbox T hT ((n : ℝ) + 1) hu)
  filter_upwards [h1.version T hT] with d hd hmem
  change ENNReal.ofReal _ < RoughPiece_sup d at hmem
  by_contra hcon
  refine absurd hmem (not_lt.mpr (iSup₂_le fun q hq => ?_))
  have hb : bigger (residD T d q.1 q.2) ≤ C0 * Real.sqrt T * ((n : ℝ) + 1
      + Real.log (2 + (|(q.1 : ℝ)| + |(q.2 : ℝ)|) / (T : ℝ) ^ (3 / 2 : ℝ))) :=
    le_of_not_gt fun hlt => hcon ⟨q.1, q.2, hlt⟩
  have hlog : Real.log (2 + (|(q.1 : ℝ)| + |(q.2 : ℝ)|) / (T : ℝ) ^ (3 / 2 : ℝ)) ≤ L0 := by
    have h0 : 0 ≤ (|(q.1 : ℝ)| + |(q.2 : ℝ)|) / (T : ℝ) ^ (3 / 2 : ℝ) := by positivity
    refine Real.log_le_log (by linarith) ?_
    have : |(q.1 : ℝ)| + |(q.2 : ℝ)| ≤ 4 := by linarith [hq.1, hq.2]
    gcongr
  have hres : |(residD T d q.1 q.2).2| ≤ bigger (residD T d q.1 q.2) := le_max_right _ _
  have hval : |(d q).2| ≤ |(residD T d q.1 q.2).2| + 4 / T := by
    have e : (residD T d q.1 q.2).2 = (d q).2 - ((q.2 : ℝ) - q.1) / T := by
      unfold residD
      rw [hd q.1 q.2]
    have h3 : |((q.2 : ℝ) - q.1) / T| ≤ 4 / T := by
      rw [abs_div, abs_of_pos hTr]
      gcongr
      have := abs_sub (q.2 : ℝ) q.1
      linarith [hq.1, hq.2]
    have h4 := abs_add_le ((residD T d q.1 q.2).2) (((q.2 : ℝ) - q.1) / T)
    rw [e, sub_add_cancel] at h4
    rw [e]
    linarith
  rw [Real.enorm_eq_ofReal_abs]
  apply ENNReal.ofReal_le_ofReal
  have h5 := mul_le_mul_of_nonneg_left (show (n : ℝ) + 1
    + Real.log (2 + (|(q.1 : ℝ)| + |(q.2 : ℝ)|) / (T : ℝ) ^ (3 / 2 : ℝ)) ≤ (n : ℝ) + 1 + L0 by
      linarith) (show 0 ≤ C0 * Real.sqrt T by positivity)
  nlinarith

/-! ### The averaged response -/

theorem RoughPiece_Y_meas (hev : EvMeasurableStmt) (δ : ℝ) : Measurable (Yof δ) := by
  have h0 : Measurable fun p : (MapData × ℝ) × ℝ => (p.1.1.ev p.1.2 p.2).2 :=
    (hev.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).snd
  have h1 : StronglyMeasurable fun p : MapData × ℝ => ∫ c in Set.Icc 0 δ, (p.1.ev p.2 c).2 :=
    h0.stronglyMeasurable.integral_prod_right'
  have h2 : StronglyMeasurable fun d : MapData =>
      ∫ a in Set.Icc 0 δ, ∫ c in Set.Icc 0 δ, (d.ev a c).2 :=
    h1.integral_prod_right'
  exact h2.measurable.const_mul _

theorem RoughPiece_slice (hev : EvMeasurableStmt) (d : MapData) (a : ℝ) :
    Measurable fun c : ℝ => (d.ev a c).2 :=
  (hev.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).snd

theorem RoughPiece_inner (hev : EvMeasurableStmt) (d : MapData) (δ : ℝ) :
    StronglyMeasurable fun a : ℝ => ∫ c in Set.Icc 0 δ, (d.ev a c).2 := by
  have h0 : Measurable fun p : ℝ × ℝ => (d.ev p.1 p.2).2 :=
    (hev.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))).snd
  exact h0.stronglyMeasurable.integral_prod_right'

/-- Integrability and the bound of an integral over `[0, δ]` of a bounded function. -/
theorem RoughPiece_int {g : ℝ → ℝ} (hg : Measurable g) {S u v : ℝ}
    (hb : ∀ x ∈ Set.Icc u v, |g x| ≤ S) : IntegrableOn g (Set.Icc u v) :=
  Measure.integrableOn_of_bounded (by simp) hg.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx => by
      rw [Real.norm_eq_abs]
      exact hb x hx)

theorem RoughPiece_abs_int {g : ℝ → ℝ} {S δ : ℝ} (hδ : 0 ≤ δ)
    (hb : ∀ x ∈ Set.Icc 0 δ, |g x| ≤ S) : |∫ x in Set.Icc 0 δ, g x| ≤ S * δ := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc 0 δ) (f := g) (C := S)
    (by simp) (fun x hx => by rw [Real.norm_eq_abs]; exact hb x hx)
  rwa [Real.norm_eq_abs, Real.volume_real_Icc_of_le hδ, sub_zero] at h

/-- Moving the integration interval left by `b` costs at most `2 b` times the supremum. -/
theorem RoughPiece_translate {g : ℝ → ℝ} (hg : Measurable g) {S δ b : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hS : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |g x| ≤ S) :
    (∫ c in Set.Icc 0 δ, g (c - b)) ≤ (∫ c in Set.Icc 0 δ, g c) + 2 * S * b := by
  have hint : ∀ u v : ℝ, -1 ≤ u → u ≤ 1 → -1 ≤ v → v ≤ 1 → IntervalIntegrable g volume u v := by
    intro u v h1 h2 h3 h4
    have h := RoughPiece_int hg (u := -1) (v := 1) hS
    refine (h.mono_set ?_).intervalIntegrable
    exact Set.uIcc_subset_Icc ⟨h1, h2⟩ ⟨h3, h4⟩
  have hconv : ∀ f : ℝ → ℝ, (∫ c in Set.Icc 0 δ, f c) = ∫ c in (0 : ℝ)..δ, f c := by
    intro f
    rw [intervalIntegral.integral_of_le hδ0, integral_Icc_eq_integral_Ioc]
  rw [hconv, hconv, intervalIntegral.integral_comp_sub_right, zero_sub]
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hint (-b) 0 (by linarith) (by linarith) (by norm_num) (by norm_num))
    (hint 0 (δ - b) (by norm_num) (by norm_num) (by linarith) (by linarith))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (δ - b) (by norm_num) (by norm_num) (by linarith) (by linarith))
    (hint (δ - b) δ (by linarith) (by linarith) (by linarith) hδ1)
  have h3 : ∀ u : ℝ, -1 ≤ u → u + b ≤ 1 → |∫ x in u..(u + b), g x| ≤ S * b := by
    intro u hu1 hu2
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := u + b) (f := g)
      (C := S) (fun x hx => by
        rw [Set.uIoc_of_le (by linarith)] at hx
        rw [Real.norm_eq_abs]
        exact hS x ⟨by linarith [hx.1], hx.2.trans hu2⟩)
    rwa [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hb0] at h
  have h4 := h3 (-b) (by linarith) (by simp)
  have h5 := h3 (δ - b) (by linarith) (by linarith)
  rw [neg_add_cancel] at h4
  rw [sub_add_cancel] at h5
  have h6 := (abs_le.mp h4).2
  have h7 := (abs_le.mp h5).1
  linarith

theorem RoughPiece_Y_abs (hb : BelowStmt) {d : MapData} (hd : RoughPiece_reg d)
    (hfin : RoughPiece_sup d ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    |Yof δ d| ≤ (RoughPiece_sup d).toReal := by
  set S := (RoughPiece_sup d).toReal with hSdef
  have hS : ∀ a ∈ Set.Icc 0 δ, ∀ c ∈ Set.Icc 0 δ, |(d.ev a c).2| ≤ S := by
    intro a ha c hc
    have h := RoughPiece_ev_le hb hd (a := a) (c := c)
      (by rw [abs_of_nonneg ha.1]; exact ha.2.trans hδ1)
      (by rw [abs_of_nonneg hc.1]; exact hc.2.trans hδ1)
    have h' := ENNReal.toReal_mono hfin h
    rwa [toReal_enorm, Real.norm_eq_abs] at h'
  have h1 : ∀ a ∈ Set.Icc 0 δ, |∫ c in Set.Icc 0 δ, (d.ev a c).2| ≤ S * δ := fun a ha =>
    RoughPiece_abs_int hδ.le (hS a ha)
  have h2 := RoughPiece_abs_int hδ.le h1
  unfold Yof
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (δ ^ 2)⁻¹), inv_mul_le_iff₀ (by positivity)]
  calc _ ≤ S * δ * δ := h2
    _ = δ ^ 2 * S := by ring

/-- From the comparison of the right responses to the comparison of the averages. -/
theorem RoughPiece_Y_diff (hev : EvMeasurableStmt) (hb : BelowStmt) {d d' : MapData}
    (hd : RoughPiece_reg d) (hd' : RoughPiece_reg d') (hfin : RoughPiece_sup d ≠ ⊤)
    (hfin' : RoughPiece_sup d' ≠ ⊤) {δ e b : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1)
    (h : ∀ a c : ℝ, |a| ≤ 1 → |c| ≤ 1 → (d.ev a c).2 - e ≤ (d'.ev a (c - b)).2) :
    Yof δ d - Yof δ d' ≤ e + 2 * b / δ * (RoughPiece_sup d').toReal := by
  set S := (RoughPiece_sup d).toReal with hSdef
  set S' := (RoughPiece_sup d').toReal with hS'def
  have key : ∀ (g : MapData), RoughPiece_reg g → RoughPiece_sup g ≠ ⊤ → ∀ a c : ℝ, |a| ≤ 1 →
      |c| ≤ 1 → |(g.ev a c).2| ≤ (RoughPiece_sup g).toReal := by
    intro g hg hgf a c ha hc
    have h' := ENNReal.toReal_mono hgf (RoughPiece_ev_le hb hg ha hc)
    rwa [toReal_enorm, Real.norm_eq_abs] at h'
  have habs : ∀ x : ℝ, x ∈ Set.Icc 0 δ → |x| ≤ 1 := fun x hx => by
    rw [abs_of_nonneg hx.1]
    exact hx.2.trans hδ1
  have hstep : ∀ a ∈ Set.Icc 0 δ, (∫ c in Set.Icc 0 δ, (d.ev a c).2)
      ≤ (∫ c in Set.Icc 0 δ, (d'.ev a c).2) + (2 * S' * b + e * δ) := by
    intro a ha
    have hi : IntegrableOn (fun c => (d.ev a c).2) (Set.Icc 0 δ) :=
      RoughPiece_int (RoughPiece_slice hev d a) (S := S)
        fun c hc => key d hd hfin a c (habs a ha) (habs c hc)
    have hm' : Measurable fun c => (d'.ev a (c - b)).2 :=
      (RoughPiece_slice hev d' a).comp (measurable_id.sub_const b)
    have hi' : IntegrableOn (fun c => (d'.ev a (c - b)).2) (Set.Icc 0 δ) := by
      refine RoughPiece_int hm' (S := S') fun c hc => key d' hd' hfin' a (c - b) (habs a ha) ?_
      rw [abs_le]
      constructor <;> linarith [hc.1, hc.2]
    have h1 : (∫ c in Set.Icc 0 δ, (d.ev a c).2)
        ≤ ∫ c in Set.Icc 0 δ, ((d'.ev a (c - b)).2 + e) := by
      refine setIntegral_mono_on hi (hi'.add (integrableOn_const (by simp))) measurableSet_Icc
        fun c hc => ?_
      have := h a c (habs a ha) (habs c hc)
      linarith
    rw [integral_add hi' (integrableOn_const (by simp)), setIntegral_const,
      Real.volume_real_Icc_of_le hδ.le, sub_zero, smul_eq_mul] at h1
    have h2 := RoughPiece_translate (RoughPiece_slice hev d' a) (S := S') hδ.le hδ1 hb0 hb1
      fun c hc => key d' hd' hfin' a c (habs a ha) (abs_le.mpr ⟨hc.1, hc.2⟩)
    linarith
  have hout : ∀ (g : MapData), RoughPiece_reg g → RoughPiece_sup g ≠ ⊤ →
      IntegrableOn (fun a => ∫ c in Set.Icc 0 δ, (g.ev a c).2) (Set.Icc 0 δ) := by
    intro g hg hgf
    refine Measure.integrableOn_of_bounded (M := (RoughPiece_sup g).toReal * δ) (by simp)
      (RoughPiece_inner hev g δ).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Icc).mono fun a ha => ?_)
    rw [Real.norm_eq_abs]
    exact RoughPiece_abs_int hδ.le fun c hc => key g hg hgf a c (habs a ha) (habs c hc)
  have h3 : (∫ a in Set.Icc 0 δ, ∫ c in Set.Icc 0 δ, (d.ev a c).2)
      ≤ ∫ a in Set.Icc 0 δ, ((∫ c in Set.Icc 0 δ, (d'.ev a c).2) + (2 * S' * b + e * δ)) :=
    setIntegral_mono_on (hout d hd hfin) ((hout d' hd' hfin').add (integrableOn_const (by simp)))
      measurableSet_Icc hstep
  rw [integral_add (hout d' hd' hfin') (integrableOn_const (by simp)), setIntegral_const,
    Real.volume_real_Icc_of_le hδ.le, sub_zero, smul_eq_mul] at h3
  unfold Yof
  have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ (δ ^ 2)⁻¹ by positivity)
  have h5 : (δ ^ 2)⁻¹ * (δ * (2 * S' * b + e * δ)) = e + 2 * b / δ * S' := by
    field_simp
    ring
  rw [mul_add, h5] at h4
  linarith

/-! ### The shifted future -/

/-- The future with inputs moved by `(b₀, b₁)` and outputs by `(6 E, -6 E)` (line 1627). -/
noncomputable def RoughPiece_shift (b0 b1 E : ℝ) (d : MapData) : MapData := fun q =>
  ((d.ev (q.1 + b0) (q.2 + b1)).1 + 6 * E, (d.ev (q.1 + b0) (q.2 + b1)).2 - 6 * E)

/-- Evaluation at fixed inputs is measurable in the map. -/
theorem RoughPiece_ev_meas (hev : EvMeasurableStmt) (α γ : ℝ) :
    Measurable fun d : MapData => d.ev α γ :=
  Measurable.comp (g := fun p : MapData × (ℝ × ℝ) => p.1.ev p.2.1 p.2.2)
    (f := fun d : MapData => (d, (α, γ))) hev (measurable_id.prodMk measurable_const)

theorem RoughPiece_shift_meas (hev : EvMeasurableStmt) (b0 b1 E : ℝ) :
    Measurable (RoughPiece_shift b0 b1 E) := by
  refine Measurable.of_eval fun q => ?_
  have h := RoughPiece_ev_meas hev (q.1 + b0) (q.2 + b1)
  exact (h.fst.add_const _).prodMk (h.snd.sub_const _)

/-- The shifted future has the law of the future (residual invariance, line 1629). -/
theorem RoughPiece_shift_law (hev : EvMeasurableStmt) {μ : ℚ → Measure MapData}
    (h : Laws μ) {l : ℚ} (hl : 0 < l) {b0 b1 E : ℝ} (hb : b1 - b0 = 6 * l * E) :
    (μ l).map (RoughPiece_shift b0 b1 E) = μ l := by
  have hlr : (0 : ℝ) < l := by exact_mod_cast hl
  set Φ : (ℚ × ℚ → ℝ × ℝ) → MapData := fun w q =>
    ((w q).1 + ((q.1 : ℝ) - q.2) / l, (w q).2 + ((q.2 : ℝ) - q.1) / l) with hΦ
  have hΦm : Measurable Φ := Measurable.of_eval fun q =>
    (((measurable_pi_apply q).fst.add_const _).prodMk ((measurable_pi_apply q).snd.add_const _))
  have hres : ∀ α γ : ℝ, Measurable fun (d : MapData) (p : ℚ × ℚ) =>
      residD l d (p.1 + α) (p.2 + γ) := by
    intro α γ
    refine Measurable.of_eval fun p => ?_
    have h := RoughPiece_ev_meas hev (p.1 + α) (p.2 + γ)
    exact (h.fst.sub_const _).prodMk (h.snd.sub_const _)
  have hres0 : Measurable fun (d : MapData) (p : ℚ × ℚ) => residD l d p.1 p.2 := by
    refine Measurable.of_eval fun p => ?_
    have h := RoughPiece_ev_meas hev p.1 p.2
    exact (h.fst.sub_const _).prodMk (h.snd.sub_const _)
  have e1 : RoughPiece_shift b0 b1 E = Φ ∘ fun (d : MapData) (p : ℚ × ℚ) =>
      residD l d (p.1 + b0) (p.2 + b1) := by
    funext d q
    have hb' : b1 = b0 + 6 * l * E := by linarith
    have c1 : ((q.1 : ℝ) + b0 - (q.2 + b1)) / l = ((q.1 : ℝ) - q.2) / l - 6 * E := by
      rw [hb']
      field_simp
      ring
    have c2 : ((q.2 : ℝ) + b1 - (q.1 + b0)) / l = ((q.2 : ℝ) - q.1) / l + 6 * E := by
      rw [hb']
      field_simp
      ring
    simp only [RoughPiece_shift, Function.comp_apply, hΦ, residD, c1, c2]
    refine Prod.ext ?_ ?_ <;> ring
  have e2 : (Φ ∘ fun (d : MapData) (p : ℚ × ℚ) => residD l d p.1 p.2) =ᵐ[μ l] id := by
    filter_upwards [h.version l hl] with d hd
    funext q
    simp only [Function.comp_apply, hΦ, residD, hd q.1 q.2, id]
    refine Prod.ext ?_ ?_ <;> simp
  rw [e1, ← Measure.map_map hΦm (hres b0 b1), h.invariant l hl b0 b1,
    Measure.map_map hΦm hres0, Measure.map_congr e2, Measure.map_id]

theorem RoughPiece_shift_ev (hb : BelowStmt) {d : MapData} (hd : RoughPiece_reg d)
    (b0 b1 E x y : ℝ) :
    (RoughPiece_shift b0 b1 E d).ev x y
      = ((d.ev (x + b0) (y + b1)).1 + 6 * E, (d.ev (x + b0) (y + b1)).2 - 6 * E) := by
  have h1 : Tendsto (fun n => ((below x n : ℝ) + b0, (below y n : ℝ) + b1)) atTop
      (𝓝[Set.Iio (x + b0) ×ˢ Set.Iio (y + b1)] (x + b0, y + b1)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨((hb x).2.2.add_const b0).prodMk_nhds ((hb y).2.2.add_const b1), ?_⟩
    refine Eventually.of_forall fun n => ⟨?_, ?_⟩
    · exact Set.mem_Iio.mpr (by linarith [(hb x).1 n])
    · exact Set.mem_Iio.mpr (by linarith [(hb y).1 n])
  have h2 := (hd.2 (x + b0) (y + b1)).comp h1
  exact (((h2.fst_nhds.add_const (6 * E)).prodMk_nhds (h2.snd_nhds.sub_const (6 * E)))).limUnder_eq

/-! ### The comparison of the two systems (lines 1631 to 1640) -/

/-- The last step: no future. The constant can be taken arbitrarily large. -/
theorem RoughPiece_cmp_last (T : ℚ) (hT : 0 < T) (K : ℝ) (hK : 0 < K) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ C₂ : ℝ, C₁ ≤ C₂ → ∀ᶠ k : ℕ in atTop, ∀ t : ℚ,
      stepLen T k ≤ t → t + stepLen T k ≤ T →
      ∀ p b b' : MapData, GoodAt K k t p → GoodAt K k (stepLen T k) b →
      GoodAt K k (stepLen T k) b' → GoodAt K k (t + stepLen T k) (glue p b) →
      cutPosition_path2 p b → cutPosition_glue2 p b' → ∀ a c : ℝ, |a| ≤ 1 → |c| ≤ 1 →
      ((glue p b).ev a c).2 - 6 * (C₂ * Real.sqrt (stepLen T k) * Lg k)
        ≤ ((glue p b').ev a
          (c - 3 * (stepLen T k) * (C₂ * Real.sqrt (stepLen T k) * Lg k))).2 := by
  obtain ⟨C1, hC1, h⟩ := compare_glued T hT K hK 0
  refine ⟨C1, hC1, fun C2 h12 => ?_⟩
  have hC2 : 0 < C2 := hC1.trans_le h12
  filter_upwards [h C2 h12, eventually_ge_atTop 2] with k hk hk2 t h1 h2 p b b' g1 g2 g3 g4 hp
    hg a c ha hc
  have := hk t h1 h2 p b b' g1 g2 g3 g4 hp hg a c (by rwa [pow_zero]) (by rwa [pow_zero])
  have hE : 0 ≤ C2 * Real.sqrt (stepLen T k) * Lg k := by
    have : 0 ≤ Lg k := le_trans zero_le_one (goodEvent_one_le_Lg hk2)
    positivity
  linarith

/-- A middle step: a preceding part and a future. The constant can be taken arbitrarily large. -/
theorem RoughPiece_cmp_mid (hb : BelowStmt) (T : ℚ) (hT : 0 < T) (K : ℝ) (hK : 0 < K) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ C₂ : ℝ, C₁ ≤ C₂ → ∀ᶠ k : ℕ in atTop, ∀ t l : ℚ,
      stepLen T k ≤ t → stepLen T k ≤ l → t + stepLen T k + l = T →
      ∀ p b b' r : MapData, GoodAt K k t p → GoodAt K k (stepLen T k) b →
      GoodAt K k (stepLen T k) b' → GoodAt K k l r →
      GoodAt K k T (glue (glue p b) r) → RoughPiece_reg r →
      ∀ E b0 b1 : ℝ, E = C₂ * Real.sqrt (stepLen T k) * Lg k → b0 = 3 * (stepLen T k) * E →
      b1 = b0 + 6 * l * E → cutPosition_path3 p b r →
      cutPosition_glue3 p b' (RoughPiece_shift b0 b1 E r) → ∀ a c : ℝ, |a| ≤ 1 → |c| ≤ 1 →
      ((glue (glue p b) r).ev a c).2 - 6 * E
        ≤ ((glue (glue p b') (RoughPiece_shift b0 b1 E r)).ev a (c - b1)).2 := by
  obtain ⟨CL, hCL, hcutL⟩ := cutPosition_left T hT K hK.le
  obtain ⟨CR, hCR, hcutR⟩ := cutPosition_right T hT K hK.le
  set M : ℝ := 3 * CL + 3 * CR + 2 with hMdef
  have hM : 1 ≤ M := by linarith
  obtain ⟨C1, hC1, hres⟩ := compare_res K hK M hM 1
  refine ⟨C1, hC1, fun C2 h12 => ?_⟩
  have hC2 : 0 < C2 := hC1.trans_le h12
  filter_upwards [eventually_ge_atTop 2, compare_small T hT C2 hC2] with k hk hsm t l hmt hml
    hsum p b b' r gp gb gb' gr gW hr E b0 b1 hEdef hb0 hb1 hpath hglue a c ha hc
  have hΛ := goodEvent_one_le_Lg hk
  have hm : 0 < stepLen T k := by
    unfold stepLen
    have : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
    positivity
  have hmr : (0 : ℝ) < stepLen T k := by exact_mod_cast hm
  set m := stepLen T k with hmdef
  have hE : 0 < E := by
    have : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmr
    have : 0 < Lg k := by linarith
    rw [hEdef]
    positivity
  have hsmall : 9 * (T : ℝ) * E ≤ 1 := by rw [hEdef]; exact hsm
  have hmT : (m : ℝ) ≤ T := by
    have h : m ≤ T := by linarith [hm.trans_le hmt, hm.trans_le hml]
    exact_mod_cast h
  have hb00 : 0 ≤ b0 := by rw [hb0]; positivity
  have hb01 : b0 ≤ 1 := by
    have : (0 : ℝ) ≤ T := by exact_mod_cast hT.le
    rw [hb0]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hE.le) hsmall
  obtain ⟨r0, z, s, s', p1, p2, p3, _, p5, _, p7, _, p9, _, p11, p12⟩ := hpath a c
  have hr0 : |r0| ≤ M * Lg k ^ 1 := by
    have h := hcutL k hk t T (hm.trans_le hmt) (by linarith [hm.trans_le hml]) le_rfl p
      (glue (glue p b) r) gp gW a c r0 p1 p2
    have h2 : CL * (Lg k + |a| + |c|) ≤ CL * (3 * Lg k) :=
      mul_le_mul_of_nonneg_left (by linarith) hCL.le
    rw [pow_one]
    nlinarith
  have hz : |z| ≤ (M - 1) * Lg k := by
    have h := hcutR k hk l T (hm.trans_le hml) (by linarith [hm.trans_le hmt]) le_rfl r
      (glue (glue p b) r) gr gW a c z p11 p12
    have h2 : CR * (Lg k + |a| + |c|) ≤ CR * (3 * Lg k) :=
      mul_le_mul_of_nonneg_left (by linarith) hCR.le
    nlinarith
  have hz1 : |z| ≤ M * Lg k ^ 1 := by rw [pow_one]; nlinarith
  have hz2 : |z - b0| ≤ M * Lg k ^ 1 := by
    have h := abs_sub z b0
    rw [abs_of_nonneg hb00] at h
    rw [pow_one]
    nlinarith
  have hEE : C1 * Real.sqrt m * Lg k ≤ E := by
    rw [hEdef]
    have : 0 ≤ Lg k := by linarith
    gcongr
  have hB := (hres k hk m b gb r0 z hr0 hz1).trans hEE
  have hB' := (hres k hk m b' gb' r0 (z - b0) hr0 hz2).trans hEE
  rw [hb0] at hB'
  obtain ⟨s1, s2⟩ := compare_short hm hB hB'
  rw [← hb0] at s1 s2
  have hS : (RoughPiece_shift b0 b1 E r).ev (z - b0) (c - b1)
      = ((r.ev z c).1 + 6 * E, (r.ev z c).2 - 6 * E) := by
    rw [RoughPiece_shift_ev hb hr, sub_add_cancel, sub_add_cancel]
  have h1 : 0 < (p.ev a r0).2 + (b'.ev r0 (z - b0)).1 := by linarith
  have h2 : 0 < (b'.ev r0 (z - b0)).2
      + ((RoughPiece_shift b0 b1 E r).ev (z - b0) (c - b1)).1 := by
    rw [hS]
    change 0 < _ + ((r.ev z c).1 + 6 * E)
    linarith
  have h3 := (hglue a (c - b1) r0 (z - b0) h1 h2).2
  rw [hS] at h3
  change (r.ev z c).2 - 6 * E ≤ _ at h3
  linarith

/-- The first step: no preceding part. -/
theorem RoughPiece_cmp_first (hb : BelowStmt) (T : ℚ) (hT : 0 < T) (K : ℝ) (hK : 0 < K) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ C₂ : ℝ, C₁ ≤ C₂ → ∀ᶠ k : ℕ in atTop, ∀ l : ℚ,
      stepLen T k ≤ l → stepLen T k + l = T →
      ∀ b b' r : MapData, GoodAt K k (stepLen T k) b →
      GoodAt K k (stepLen T k) b' → GoodAt K k l r →
      GoodAt K k T (glue b r) → RoughPiece_reg r →
      ∀ E b0 b1 : ℝ, E = C₂ * Real.sqrt (stepLen T k) * Lg k → b0 = 3 * (stepLen T k) * E →
      b1 = b0 + 6 * l * E → cutPosition_path2 b r →
      cutPosition_glue2 b' (RoughPiece_shift b0 b1 E r) → ∀ a c : ℝ, |a| ≤ 1 → |c| ≤ 1 →
      ((glue b r).ev a c).2 - 6 * E
        ≤ ((glue b' (RoughPiece_shift b0 b1 E r)).ev a (c - b1)).2 := by
  obtain ⟨CR, hCR, hcutR⟩ := cutPosition_right T hT K hK.le
  set M : ℝ := 3 * CR + 2 with hMdef
  have hM : 1 ≤ M := by linarith
  obtain ⟨C1, hC1, hres⟩ := compare_res K hK M hM 1
  refine ⟨C1, hC1, fun C2 h12 => ?_⟩
  have hC2 : 0 < C2 := hC1.trans_le h12
  filter_upwards [eventually_ge_atTop 2, compare_small T hT C2 hC2] with k hk hsm l hml
    hsum b b' r gb gb' gr gW hr E b0 b1 hEdef hb0 hb1 hpath hglue a c ha hc
  have hΛ := goodEvent_one_le_Lg hk
  have hm : 0 < stepLen T k := by
    unfold stepLen
    have : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
    positivity
  have hmr : (0 : ℝ) < stepLen T k := by exact_mod_cast hm
  set m := stepLen T k with hmdef
  have hE : 0 < E := by
    have : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmr
    have : 0 < Lg k := by linarith
    rw [hEdef]
    positivity
  have hsmall : 9 * (T : ℝ) * E ≤ 1 := by rw [hEdef]; exact hsm
  have hmT : (m : ℝ) ≤ T := by
    have h : m ≤ T := by linarith [hm.trans_le hml]
    exact_mod_cast h
  have hb00 : 0 ≤ b0 := by rw [hb0]; positivity
  have hb01 : b0 ≤ 1 := by
    have : (0 : ℝ) ≤ T := by exact_mod_cast hT.le
    rw [hb0]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hE.le) hsmall
  obtain ⟨z, s, p1, _, p3, _, p5, _, p7, p8⟩ := hpath a c
  have ha1 : |a| ≤ M * Lg k ^ 1 := by rw [pow_one]; nlinarith
  have hz : |z| ≤ (M - 1) * Lg k := by
    have h := hcutR k hk l T (hm.trans_le hml) (by linarith) le_rfl r (glue b r) gr gW a c z p7 p8
    have h2 : CR * (Lg k + |a| + |c|) ≤ CR * (3 * Lg k) :=
      mul_le_mul_of_nonneg_left (by linarith) hCR.le
    nlinarith
  have hz1 : |z| ≤ M * Lg k ^ 1 := by rw [pow_one]; nlinarith
  have hz2 : |z - b0| ≤ M * Lg k ^ 1 := by
    have h := abs_sub z b0
    rw [abs_of_nonneg hb00] at h
    rw [pow_one]
    nlinarith
  have hEE : C1 * Real.sqrt m * Lg k ≤ E := by
    rw [hEdef]
    have : 0 ≤ Lg k := by linarith
    gcongr
  have hB := (hres k hk m b gb a z ha1 hz1).trans hEE
  have hB' := (hres k hk m b' gb' a (z - b0) ha1 hz2).trans hEE
  rw [hb0] at hB'
  obtain ⟨s1, s2⟩ := compare_short hm hB hB'
  rw [← hb0] at s1 s2
  have hS : (RoughPiece_shift b0 b1 E r).ev (z - b0) (c - b1)
      = ((r.ev z c).1 + 6 * E, (r.ev z c).2 - 6 * E) := by
    rw [RoughPiece_shift_ev hb hr, sub_add_cancel, sub_add_cancel]
  have h2 : 0 < (b'.ev a (z - b0)).2
      + ((RoughPiece_shift b0 b1 E r).ev (z - b0) (c - b1)).1 := by
    rw [hS]
    change 0 < _ + ((r.ev z c).1 + 6 * E)
    linarith
  have h3 := (hglue a (c - b1) (z - b0) h2).2
  rw [hS] at h3
  change (r.ev z c).2 - 6 * E ≤ _ at h3
  linarith

/-! ### The variance estimate (lines 1642 to 1649) -/

/-- The variance is at most the mean square difference of two independent copies. -/
theorem RoughPiece_var {β : Type*} [MeasurableSpace β] (ν : Measure β) [IsProbabilityMeasure ν]
    (f : β → ℝ) (hf : Measurable f) (hfi : Integrable f ν) :
    evariance f ν ≤ 2 * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (max (f x - f y) 0 ^ 2) ∂ν ∂ν := by
  have hjensen : ∀ g : β → ℝ, Measurable g → ‖∫ y, g y ∂ν‖ₑ ^ 2 ≤ ∫⁻ y, ‖g y‖ₑ ^ 2 ∂ν := by
    intro g hg
    have h1 : ‖∫ y, g y ∂ν‖ₑ ≤ eLpNorm g 1 ν := by
      rw [eLpNorm_one_eq_lintegral_enorm hg.aestronglyMeasurable]
      exact enorm_integral_le_lintegral_enorm _
    have h2 := h1.trans (eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) (by norm_num))
    refine (pow_le_pow_left' h2 2).trans (le_of_eq ?_)
    have h3 := eLpNorm_nnreal_pow_eq_lintegral (μ := ν) (f := g) (p := 2) two_ne_zero
      hg.aestronglyMeasurable
    simpa using h3
  have hpt : ∀ x, ‖f x - ∫ y, f y ∂ν‖ₑ ^ 2 ≤ ∫⁻ y, (ENNReal.ofReal (max (f x - f y) 0 ^ 2)
      + ENNReal.ofReal (max (f y - f x) 0 ^ 2)) ∂ν := by
    intro x
    have e : f x - ∫ y, f y ∂ν = ∫ y, (f x - f y) ∂ν := by
      rw [integral_sub (integrable_const _) hfi, integral_const, probReal_univ, one_smul]
    rw [e]
    refine (hjensen _ (measurable_const.sub hf)).trans (lintegral_mono fun y => ?_)
    simp only [Pi.sub_apply]
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rcases le_total (f x - f y) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ f y - f x)]
      nlinarith
    · rw [max_eq_left h, max_eq_right (by linarith : f y - f x ≤ 0)]
      nlinarith
  have hm : Measurable fun z : β × β => ENNReal.ofReal (max (f z.1 - f z.2) 0 ^ 2) := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact (((hf.comp measurable_fst).sub (hf.comp measurable_snd)).max measurable_const).pow_const 2
  have hm' : Measurable fun z : β × β => ENNReal.ofReal (max (f z.2 - f z.1) 0 ^ 2) :=
    hm.comp measurable_swap
  unfold evariance
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  have h1 : ∀ x, ∫⁻ y, (ENNReal.ofReal (max (f x - f y) 0 ^ 2)
      + ENNReal.ofReal (max (f y - f x) 0 ^ 2)) ∂ν
      = (∫⁻ y, ENNReal.ofReal (max (f x - f y) 0 ^ 2) ∂ν)
        + ∫⁻ y, ENNReal.ofReal (max (f y - f x) 0 ^ 2) ∂ν := fun x =>
    lintegral_add_left (hm.comp measurable_prodMk_left) _
  simp only [h1]
  rw [lintegral_add_left hm.lintegral_prod_right', two_mul]
  congr 1
  exact (lintegral_lintegral_swap
    (f := fun x y => ENNReal.ofReal (max (f x - f y) 0 ^ 2)) hm.aemeasurable).symm

/-- The square of the positive part of a mean is at most the mean square of the positive part. -/
theorem RoughPiece_pos {γ : Type*} [MeasurableSpace γ] (ν : Measure γ) [IsProbabilityMeasure ν]
    (g : γ → ℝ) (hg : Measurable g) (hgi : Integrable g ν) :
    ENNReal.ofReal (max (∫ x, g x ∂ν) 0 ^ 2) ≤ ∫⁻ x, ENNReal.ofReal (max (g x) 0 ^ 2) ∂ν := by
  set h : γ → ℝ := fun x => max (g x) 0 with hh
  have hhm : Measurable h := hg.max measurable_const
  have h0 : max (∫ x, g x ∂ν) 0 ≤ ∫ x, h x ∂ν := by
    refine max_le (integral_mono hgi hgi.pos_part fun x => le_max_left _ _) ?_
    exact integral_nonneg fun x => le_max_right _ _
  have h1 : ENNReal.ofReal (max (∫ x, g x ∂ν) 0) ≤ eLpNorm h 1 ν := by
    refine (ENNReal.ofReal_le_ofReal h0).trans ?_
    rw [eLpNorm_one_eq_lintegral_enorm hhm.aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal (f := h) hgi.pos_part
        (Eventually.of_forall fun x => le_max_right _ _)]
    exact lintegral_mono fun x => Real.ofReal_le_enorm _
  have h2 := h1.trans (eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) (by norm_num))
  rw [ENNReal.ofReal_pow (le_max_right _ _)]
  refine (pow_le_pow_left' h2 2).trans (le_of_eq ?_)
  have h3 := eLpNorm_nnreal_pow_eq_lintegral (μ := ν) (f := h) (p := 2) two_ne_zero
    hhm.aestronglyMeasurable
  have h4 : ∀ x, ‖h x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (h x ^ 2) := fun x => by
    rw [Real.enorm_eq_ofReal (le_max_right _ _), ENNReal.ofReal_rpow_of_nonneg
      (le_max_right _ _) zero_le_two, Real.rpow_two]
  have h5 : eLpNorm h 2 ν ^ 2 = ∫⁻ x, ‖h x‖ₑ ^ (2 : ℝ) ∂ν := by simpa using h3
  rw [h5]
  exact lintegral_congr h4

/-- The pointwise bound for the square of the positive part of the difference. -/
theorem RoughPiece_point {Ω : Type*} (Bad : Set Ω) (ω : Ω) {y y' e c : ℝ} {U U' lam : ℝ≥0∞}
    (hlam : lam ≠ 0) (hlam' : lam ≠ ⊤) (hU : U ≠ ⊤) (hU' : U' ≠ ⊤)
    (hy : |y| ≤ U.toReal) (hy' : |y'| ≤ U'.toReal) (he : 0 ≤ e) (hc : 0 ≤ c)
    (hgood : ω ∉ Bad → y - y' ≤ e + c * U'.toReal) :
    ENNReal.ofReal (max (y - y') 0 ^ 2) ≤ ENNReal.ofReal (2 * e ^ 2)
      + ENNReal.ofReal (2 * c ^ 2) * U' ^ 2 + Bad.indicator (fun _ => lam) ω
      + lam⁻¹ * (U + U') ^ 4 := by
  by_cases hω : ω ∈ Bad
  · have h1 : max (y - y') 0 ≤ (U + U').toReal := by
      rw [ENNReal.toReal_add hU hU']
      refine max_le ?_ (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      linarith [(abs_le.mp hy).2, (abs_le.mp hy').1]
    have h2 : ENNReal.ofReal (max (y - y') 0 ^ 2) ≤ (U + U') ^ 2 := by
      rw [ENNReal.ofReal_pow (le_max_right _ _)]
      refine pow_le_pow_left' ?_ 2
      exact ENNReal.ofReal_le_of_le_toReal h1
    have h3 : (U + U') ^ 2 ≤ lam + lam⁻¹ * (U + U') ^ 4 := by
      rcases le_total ((U + U') ^ 2) lam with h | h
      · exact h.trans le_self_add
      refine le_trans ?_ le_add_self
      rw [show (U + U') ^ 4 = (U + U') ^ 2 * (U + U') ^ 2 by ring, ← mul_assoc]
      refine le_mul_of_one_le_left bot_le ?_
      rw [← ENNReal.inv_mul_cancel hlam hlam']
      exact mul_le_mul_right h _
    rw [Set.indicator_of_mem hω]
    refine (h2.trans h3).trans ?_
    exact add_le_add le_add_self le_rfl
  · have h1 := hgood hω
    have hU0 : 0 ≤ U'.toReal := ENNReal.toReal_nonneg
    have h2 : max (y - y') 0 ^ 2 ≤ 2 * e ^ 2 + 2 * c ^ 2 * U'.toReal ^ 2 := by
      have h3 : max (y - y') 0 ≤ e + c * U'.toReal :=
        max_le h1 (add_nonneg he (mul_nonneg hc hU0))
      have h4 := pow_le_pow_left₀ (le_max_right _ _) h3 2
      nlinarith [sq_nonneg (e - c * U'.toReal)]
    have h5 : ENNReal.ofReal (max (y - y') 0 ^ 2)
        ≤ ENNReal.ofReal (2 * e ^ 2) + ENNReal.ofReal (2 * c ^ 2) * U' ^ 2 := by
      refine (ENNReal.ofReal_le_ofReal h2).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (show 0 ≤ 2 * c ^ 2 by positivity), ENNReal.ofReal_pow hU0,
        ENNReal.ofReal_toReal hU']
    exact h5.trans (le_trans le_self_add le_self_add)

/-- The integral estimate over the two samples of the current interval. -/
theorem RoughPiece_core {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (ν1 : Measure α) (ν2 : Measure β) (ν3 : Measure γ)
    [IsProbabilityMeasure ν1] [IsProbabilityMeasure ν2] [IsProbabilityMeasure ν3]
    (Y : α × β × γ → ℝ) (U : α × β × γ → ℝ≥0∞) (hY : Measurable Y) (hUm : Measurable U)
    (S : γ → γ) (hS : MeasurePreserving S ν3 ν3) (M : ℝ≥0∞) (hM : M ≠ ⊤)
    (hmom : ∫⁻ x, U x ^ 4 ∂ν1.prod (ν2.prod ν3) ≤ M)
    (hYU : ∀ᵐ x ∂ν1.prod (ν2.prod ν3), |Y x| ≤ (U x).toReal)
    (e c : ℝ) (he : 0 ≤ e) (hc : 0 ≤ c) (lam : ℝ≥0∞) (hlam : lam ≠ 0) (hlam' : lam ≠ ⊤)
    (Bad : Set (α × β × β × γ))
    (hgood : ∀ᵐ ω ∂ν1.prod (ν2.prod (ν2.prod ν3)), ω ∉ Bad →
      Y (ω.1, ω.2.1, ω.2.2.2) - Y (ω.1, ω.2.2.1, S ω.2.2.2)
        ≤ e + c * (U (ω.1, ω.2.2.1, S ω.2.2.2)).toReal) :
    ∫⁻ p, evariance (fun b => ∫ r, Y (p, b, r) ∂ν3) ν2 ∂ν1
      ≤ 2 * (ENNReal.ofReal (2 * e ^ 2) + ENNReal.ofReal (2 * c ^ 2) * (1 + M)
        + lam * ν1.prod (ν2.prod (ν2.prod ν3)) Bad + lam⁻¹ * (32 * M)) := by
  set ν := ν1.prod (ν2.prod (ν2.prod ν3)) with hν
  set π1 : α × β × β × γ → α × β × γ := fun ω => (ω.1, ω.2.1, ω.2.2.2) with hπ1
  set π2 : α × β × β × γ → α × β × γ := fun ω => (ω.1, ω.2.2.1, S ω.2.2.2) with hπ2
  have mp1 : MeasurePreserving π1 ν (ν1.prod (ν2.prod ν3)) :=
    (MeasurePreserving.id ν1).prod
      ((MeasurePreserving.id ν2).prod (measurePreserving_snd (μ := ν2) (ν := ν3)))
  have mp2 : MeasurePreserving π2 ν (ν1.prod (ν2.prod ν3)) :=
    (MeasurePreserving.id ν1).prod
      (((MeasurePreserving.id ν2).prod hS).comp
        (measurePreserving_snd (μ := ν2) (ν := ν2.prod ν3)))
  have hfin : ∀ᵐ x ∂ν1.prod (ν2.prod ν3), U x ≠ ⊤ := by
    have h := ae_lt_top (hUm.pow_const 4) (ne_top_of_le_ne_top hM hmom)
    filter_upwards [h] with x hx h'
    rw [h'] at hx
    simp at hx
  have hYi : Integrable Y (ν1.prod (ν2.prod ν3)) := by
    refine ⟨hY.aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono_ae (g := fun x => 1 + U x ^ 4) ?_) ?_
    · filter_upwards [hYU, hfin] with x hx hx'
      have h1 : ‖Y x‖ₑ ≤ U x := by
        rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_of_le_toReal hx
      refine h1.trans ?_
      rcases le_total (U x) 1 with h | h
      · exact h.trans le_self_add
      · exact (le_self_pow₀ h (by norm_num)).trans le_add_self
    · rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, (hmom.trans_lt hM.lt_top)⟩
  set f : α → β → ℝ := fun p b => ∫ r, Y (p, b, r) ∂ν3 with hf
  have hfm : Measurable fun z : α × β => f z.1 z.2 := by
    have h : Measurable fun w : (α × β) × γ => Y (w.1.1, w.1.2, w.2) :=
      hY.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hgood1 : ∀ᵐ p ∂ν1, Integrable (f p) ν2 ∧ ∀ᵐ b ∂ν2, Integrable (fun r => Y (p, b, r)) ν3 := by
    filter_upwards [hYi.prod_right_ae] with p hp
    exact ⟨hp.integral_prod_left, hp.prod_right_ae⟩
  set D : α × β × β × γ → ℝ := fun ω => Y (π1 ω) - Y (π2 ω) with hD
  have hDm : Measurable fun ω => ENNReal.ofReal (max (D ω) 0 ^ 2) :=
    ENNReal.measurable_ofReal.comp
      ((((hY.comp mp1.measurable).sub (hY.comp mp2.measurable)).max measurable_const).pow_const 2)
  have hstep : ∫⁻ p, evariance (f p) ν2 ∂ν1 ≤ 2 * ∫⁻ ω, ENNReal.ofReal (max (D ω) 0 ^ 2) ∂ν := by
    have h1 : ∀ᵐ p ∂ν1, evariance (f p) ν2 ≤ 2 * ∫⁻ z, ENNReal.ofReal (max (D (p, z)) 0 ^ 2)
        ∂ν2.prod (ν2.prod ν3) := by
      filter_upwards [hgood1] with p hp
      have hm : Measurable (f p) := hfm.comp measurable_prodMk_left
      refine (RoughPiece_var ν2 (f p) hm hp.1).trans (mul_le_mul_right ?_ 2)
      have hm1 : Measurable fun z : β × β × γ => ENNReal.ofReal (max (D (p, z)) 0 ^ 2) :=
        hDm.comp measurable_prodMk_left
      rw [lintegral_prod _ hm1.aemeasurable]
      refine lintegral_mono_ae ?_
      filter_upwards [hp.2] with b hb
      have hm2 : Measurable fun w : β × γ => ENNReal.ofReal (max (D (p, b, w)) 0 ^ 2) :=
        hm1.comp measurable_prodMk_left
      rw [lintegral_prod _ hm2.aemeasurable]
      refine lintegral_mono_ae ?_
      filter_upwards [hp.2] with b' hb'
      have hmY : ∀ x : β, Measurable fun r => Y (p, x, r) := fun x =>
        hY.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      have hbS : Integrable (fun r => Y (p, b', S r)) ν3 := hS.integrable_comp_of_integrable hb'
      have e1 : f p b' = ∫ r, Y (p, b', S r) ∂ν3 := by
        have h := integral_map (μ := ν3) (φ := S) hS.measurable.aemeasurable
          (f := fun r => Y (p, b', r)) (hmY b').aestronglyMeasurable
        rwa [hS.map_eq] at h
      have e2 : f p b - f p b' = ∫ r, (Y (p, b, r) - Y (p, b', S r)) ∂ν3 := by
        rw [integral_sub hb hbS, e1]
      rw [e2]
      exact RoughPiece_pos ν3 _ ((hmY b).sub ((hmY b').comp hS.measurable)) (hb.sub hbS)
    refine (lintegral_mono_ae h1).trans (le_of_eq ?_)
    rw [lintegral_const_mul 2 hDm.lintegral_prod_right', hν, lintegral_prod _ hDm.aemeasurable]
  refine hstep.trans (mul_le_mul_right ?_ 2)
  have hpt : ∀ᵐ ω ∂ν, ENNReal.ofReal (max (D ω) 0 ^ 2) ≤ ENNReal.ofReal (2 * e ^ 2)
      + ENNReal.ofReal (2 * c ^ 2) * (1 + U (π2 ω) ^ 4)
      + (toMeasurable ν Bad).indicator (fun _ => lam) ω
      + lam⁻¹ * (16 * (U (π1 ω) ^ 4 + U (π2 ω) ^ 4)) := by
    filter_upwards [hgood, mp1.quasiMeasurePreserving.ae hYU,
      mp2.quasiMeasurePreserving.ae hYU, mp1.quasiMeasurePreserving.ae hfin,
      mp2.quasiMeasurePreserving.ae hfin] with ω h1 h2 h3 h4 h5
    have h := RoughPiece_point (toMeasurable ν Bad) ω (y := Y (π1 ω)) (y' := Y (π2 ω)) hlam hlam'
      h4 h5 h2 h3 he hc fun hω => h1 fun hb => hω (subset_toMeasurable ν Bad hb)
    refine h.trans (add_le_add (add_le_add (add_le_add le_rfl ?_) le_rfl) ?_)
    · refine mul_le_mul_right ?_ _
      rcases le_total (U (π2 ω)) 1 with h' | h'
      · exact (pow_le_one' h' 2).trans le_self_add
      · exact (pow_le_pow_right₀ h' (by norm_num)).trans le_add_self
    · refine mul_le_mul_right ?_ _
      set x := U (π1 ω)
      set y := U (π2 ω)
      have h16 : ∀ u v : ℝ≥0∞, u ≤ v → (u + v) ^ 4 ≤ 16 * v ^ 4 := fun u v huv => by
        refine (pow_le_pow_left' (add_le_add huv le_rfl) 4).trans (le_of_eq ?_)
        rw [← two_mul, mul_pow]
        norm_num
      rcases le_total x y with h' | h'
      · exact (h16 x y h').trans (mul_le_mul_right le_add_self _)
      · rw [add_comm x y]
        exact (h16 y x h').trans (mul_le_mul_right le_self_add _)
  refine (lintegral_mono_ae hpt).trans ?_
  have m1 : Measurable fun ω => U (π1 ω) ^ 4 := (hUm.comp mp1.measurable).pow_const 4
  have m2 : Measurable fun ω => U (π2 ω) ^ 4 := (hUm.comp mp2.measurable).pow_const 4
  have i1 : ∫⁻ ω, U (π1 ω) ^ 4 ∂ν ≤ M := (mp1.lintegral_comp (hUm.pow_const 4)).trans_le hmom
  have i2 : ∫⁻ ω, U (π2 ω) ^ 4 ∂ν ≤ M := (mp2.lintegral_comp (hUm.pow_const 4)).trans_le hmom
  have hBm : Measurable ((toMeasurable ν Bad).indicator fun _ => lam) :=
    measurable_const.indicator (measurableSet_toMeasurable ν Bad)
  have m3 : Measurable fun ω => ENNReal.ofReal (2 * c ^ 2) * (1 + U (π2 ω) ^ 4) :=
    (measurable_const.add m2).const_mul _
  have mA : Measurable fun ω => ENNReal.ofReal (2 * e ^ 2)
      + ENNReal.ofReal (2 * c ^ 2) * (1 + U (π2 ω) ^ 4) := measurable_const.add m3
  have mB : Measurable fun ω => ENNReal.ofReal (2 * e ^ 2)
      + ENNReal.ofReal (2 * c ^ 2) * (1 + U (π2 ω) ^ 4)
      + (toMeasurable ν Bad).indicator (fun _ => lam) ω := mA.add hBm
  rw [lintegral_add_left mB, lintegral_add_left mA, lintegral_add_left measurable_const]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · rw [lintegral_const, measure_univ, mul_one]
  · have hm2 : Measurable fun ω => 1 + U (π2 ω) ^ 4 := measurable_const.add m2
    rw [lintegral_const_mul _ hm2, lintegral_add_left measurable_const,
      lintegral_const, measure_univ, mul_one]
    exact mul_le_mul_right (add_le_add le_rfl i2) _
  · rw [lintegral_indicator_const (measurableSet_toMeasurable ν Bad), measure_toMeasurable]
  · have m4 : Measurable fun ω => 16 * (U (π1 ω) ^ 4 + U (π2 ω) ^ 4) := (m1.add m2).const_mul 16
    rw [lintegral_const_mul _ m4, lintegral_const_mul 16 (f := fun ω => U (π1 ω) ^ 4
      + U (π2 ω) ^ 4) (m1.add m2), lintegral_add_left m1]
    refine mul_le_mul_right ?_ _
    refine (mul_le_mul_right (add_le_add i1 i2) 16).trans (le_of_eq ?_)
    ring

/-! ### One step -/

theorem RoughPiece_prob {μ : ℚ → Measure MapData} (h : Laws μ) {s : ℚ} (hs : 0 ≤ s) :
    IsProbabilityMeasure (lawAt μ s) := by
  unfold lawAt
  split_ifs with h0
  · infer_instance
  · exact h.prob s (lt_of_le_of_ne hs (Ne.symm h0))

theorem RoughPiece_pre {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ν : Measure α}
    {ρ : Measure β} {f : α → β} (hf : MeasurePreserving f ν ρ) (s : Set β) :
    ν (f ⁻¹' s) ≤ ρ s := by
  rw [← hf.map_eq]
  exact Measure.le_map_apply hf.measurable.aemeasurable s

/-- The whole map has the law of the map of the whole interval. -/
theorem RoughPiece_law (hgl : GlueMeasurableStmt) {μ : ℚ → Measure MapData} (h : Laws μ)
    (t m l T : ℚ) (ht : 0 ≤ t) (hm : 0 < m) (hl : 0 ≤ l) (hne : t ≠ 0 ∨ l ≠ 0)
    (hsum : t + m + l = T) :
    MeasurePreserving (fun x : MapData × MapData × MapData => join3 t l x.1 x.2.1 x.2.2)
      ((lawAt μ t).prod ((μ m).prod (lawAt μ l))) (μ T) := by
  have := h.prob m hm
  have hprob : ∀ s : ℚ, 0 ≤ s → IsProbabilityMeasure (lawAt μ s) := by
    intro s hs
    unfold lawAt
    split_ifs with h0
    · infer_instance
    · exact h.prob s (lt_of_le_of_ne hs (Ne.symm h0))
  have := hprob t ht
  have := hprob l hl
  have hglue : ∀ a b : ℚ, 0 < a → 0 < b →
      MeasurePreserving (fun p : MapData × MapData => glue p.1 p.2) ((μ a).prod (μ b))
        (μ (a + b)) :=
    fun a b ha hb => ⟨hgl, (h.glued a b ha hb).symm⟩
  by_cases ht0 : t = 0
  · have hl0 : l ≠ 0 := hne.resolve_left (not_not_intro ht0)
    have hl' : 0 < l := lt_of_le_of_ne hl (Ne.symm hl0)
    have e : lawAt μ l = μ l := by unfold lawAt; rw [ite_eq_right hl0]
    have eT : T = m + l := by rw [← hsum, ht0, zero_add]
    have ef : (fun x : MapData × MapData × MapData => join3 t l x.1 x.2.1 x.2.2)
        = (fun p : MapData × MapData => glue p.1 p.2) ∘ Prod.snd := by
      funext x
      simp [join3, ht0, hl0]
    rw [ef, e, eT]
    have := h.prob l hl'
    exact (hglue m l hm hl').comp (measurePreserving_snd (μ := lawAt μ t))
  have ht' : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have e : lawAt μ t = μ t := by unfold lawAt; rw [ite_eq_right ht0]
  have := h.prob t ht'
  by_cases hl0 : l = 0
  · have e' : lawAt μ l = Measure.dirac 0 := by unfold lawAt; rw [ite_eq_left hl0]
    have eT : T = t + m := by rw [← hsum, hl0, add_zero]
    have ef : (fun x : MapData × MapData × MapData => join3 t l x.1 x.2.1 x.2.2)
        = (fun p : MapData × MapData => glue p.1 p.2) ∘ Prod.map id Prod.fst := by
      funext x
      simp [join3, ht0, hl0]
    rw [ef, e, eT]
    exact (hglue t m ht' hm).comp
      ((MeasurePreserving.id (μ t)).prod (measurePreserving_fst (ν := lawAt μ l)))
  have hl' : 0 < l := lt_of_le_of_ne hl (Ne.symm hl0)
  have e' : lawAt μ l = μ l := by unfold lawAt; rw [ite_eq_right hl0]
  have := h.prob l hl'
  have ef : (fun x : MapData × MapData × MapData => join3 t l x.1 x.2.1 x.2.2)
      = (fun p : MapData × MapData => glue p.1 p.2)
        ∘ Prod.map (fun p : MapData × MapData => glue p.1 p.2) id
        ∘ MeasurableEquiv.prodAssoc.symm := by
    funext x
    simp only [join3, ite_eq_right ht0, ite_eq_right hl0]
    rfl
  have h1 := (measurePreserving_prodAssoc (μ t) (μ m) (μ l)).symm MeasurableEquiv.prodAssoc
  have htm : 0 < t + m := by linarith
  have := h.prob (t + m) htm
  have h2 := (hglue t m ht' hm).prod (MeasurePreserving.id (μ l))
  rw [ef, e, e', ← hsum]
  exact (hglue (t + m) l htm hl').comp (h2.comp h1)

/-- The numbers at the end of the proof (lines 1647 to 1649). -/
theorem RoughPiece_num {C2 C0 Mr T δ m Λ E b1 x : ℝ} (hC0 : 0 < C0) (hMr : 0 ≤ Mr) (_hT : 0 < T)
    (hδ : 0 < δ) (hE2 : E ^ 2 = C2 ^ 2 * (m * Λ ^ 2)) (hb10 : 0 ≤ b1) (hb1 : b1 ≤ 9 * T * E)
    (hx : x ≤ m * Λ ^ 2 / T) :
    2 * (2 * (6 * E) ^ 2 + 2 * (2 * b1 / δ) ^ 2 * (1 + Mr) + 5 * C0 * x + x * (32 * Mr))
      ≤ 2 * (72 * C2 ^ 2 + 648 * T ^ 2 * C2 ^ 2 / δ ^ 2 * (1 + Mr) + (5 * C0 + 32 * Mr) / T)
        * m * Λ ^ 2 := by
  have hc : 0 ≤ 2 * b1 / δ := by positivity
  have hc2 : (2 * b1 / δ) ^ 2 ≤ 324 * T ^ 2 / δ ^ 2 * E ^ 2 := by
    have h : 2 * b1 / δ ≤ 18 * T * E / δ := div_le_div_of_nonneg_right (by linarith) hδ.le
    refine (pow_le_pow_left₀ hc h 2).trans (le_of_eq ?_)
    ring
  rw [hE2] at hc2
  have h1 := mul_le_mul_of_nonneg_right hc2 (show 0 ≤ 2 * (1 + Mr) by linarith)
  have h2 := mul_le_mul_of_nonneg_left hx (show 0 ≤ 5 * C0 + 32 * Mr by linarith)
  have e : 2 * (72 * C2 ^ 2 + 648 * T ^ 2 * C2 ^ 2 / δ ^ 2 * (1 + Mr) + (5 * C0 + 32 * Mr) / T)
        * m * Λ ^ 2
      = 2 * (72 * C2 ^ 2 * (m * Λ ^ 2) + 648 * T ^ 2 * C2 ^ 2 / δ ^ 2 * (1 + Mr) * (m * Λ ^ 2)
        + (5 * C0 + 32 * Mr) * (m * Λ ^ 2 / T)) := by ring
  have e' : 324 * T ^ 2 / δ ^ 2 * (C2 ^ 2 * (m * Λ ^ 2)) * (2 * (1 + Mr))
      = 648 * T ^ 2 * C2 ^ 2 / δ ^ 2 * (1 + Mr) * (m * Λ ^ 2) := by ring
  rw [e, show (6 * E) ^ 2 = 36 * E ^ 2 by ring, hE2]
  rw [e'] at h1
  linarith

theorem RoughPiece_holds : RoughPiece := by
  intro hbelow hev hgl μ hL hP δ hδ hδ1 T hT
  obtain ⟨K, C0, hK, hC0, htail⟩ := goodEvent_tail hP T hT
  obtain ⟨Ca, hCa, hlast⟩ := RoughPiece_cmp_last T hT K hK
  obtain ⟨Cm, _, hmid⟩ := RoughPiece_cmp_mid hbelow T hT K hK
  obtain ⟨Cf, _, hfirst⟩ := RoughPiece_cmp_first hbelow T hT K hK
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hmom := RoughPiece_moment hL hP T hT
  obtain ⟨Mr, hMr0, hMe⟩ : ∃ Mr : ℝ, 0 ≤ Mr ∧
      ∫⁻ d, RoughPiece_sup d ^ 4 ∂μ T = ENNReal.ofReal Mr :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hmom).symm⟩
  have := hL.prob T hT
  have hregT := RoughPiece_ae_reg hL hT
  have hfinT : ∀ᵐ d ∂μ T, RoughPiece_sup d ≠ ⊤ := by
    filter_upwards [ae_lt_top (RoughPiece_sup_meas.pow_const 4) hmom] with d hd h
    rw [h] at hd
    simp at hd
  -- the unit `E` must be large enough for all three kinds of step
  obtain ⟨C2, ha, hm', hf⟩ : ∃ C2 : ℝ, Ca ≤ C2 ∧ Cm ≤ C2 ∧ Cf ≤ C2 :=
    ⟨max Ca (max Cm Cf), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have hC2 : 0 < C2 := hCa.trans_le ha
  refine ⟨2 * (72 * C2 ^ 2 + 648 * (T : ℝ) ^ 2 * C2 ^ 2 / δ ^ 2 * (1 + Mr)
    + (5 * C0 + 32 * Mr) / T), ?_, ?_⟩
  · have h1 : 0 < 72 * C2 ^ 2 := by positivity
    have h2 : 0 ≤ 648 * (T : ℝ) ^ 2 * C2 ^ 2 / δ ^ 2 * (1 + Mr) := by positivity
    have h3 : 0 ≤ (5 * C0 + 32 * Mr) / (T : ℝ) := div_nonneg (by positivity) hTr.le
    linarith
  filter_upwards [eventually_ge_atTop 2, compare_small T hT C2 hC2, hlast C2 ha, hmid C2 hm',
    hfirst C2 hf] with k hk hsm hlastk hmidk hfirstk j hj
  have hΛ := goodEvent_one_le_Lg hk
  obtain ⟨m, hmdef⟩ : ∃ m, m = stepLen T k := ⟨_, rfl⟩
  obtain ⟨t, htdef⟩ : ∃ t, t = preLen T k j := ⟨_, rfl⟩
  obtain ⟨l, hldef⟩ : ∃ l, l = postLen T k j := ⟨_, rfl⟩
  have hk0 : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have hmk : T / (k : ℚ) ^ 4 = m := hmdef.symm
  have hm : 0 < m := by
    rw [← hmk]
    positivity
  have ht : 0 ≤ t := by
    rw [htdef, preLen, ← hmdef]
    exact mul_nonneg (Nat.cast_nonneg _) hm.le
  have hl : 0 ≤ l := by
    rw [hldef, postLen, ← hmdef]
    exact mul_nonneg (Nat.cast_nonneg _) hm.le
  have hsum : t + m + l = T := by
    have h : j + 1 + (k ^ 4 - 1 - j) = k ^ 4 := by omega
    have h' : (j : ℚ) + 1 + ((k ^ 4 - 1 - j : ℕ) : ℚ) = (k : ℚ) ^ 4 := by exact_mod_cast h
    rw [htdef, hldef, preLen, postLen, ← hmdef, ← add_one_mul, ← add_mul, h', ← hmk]
    field_simp
  have hmt : t ≠ 0 → m ≤ t := by
    intro h
    have hj0 : j ≠ 0 := fun h' => h (by simp [htdef, preLen, h'])
    rw [htdef, preLen, ← hmdef]
    exact le_mul_of_one_le_left hm.le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0)
  have hml : l ≠ 0 → m ≤ l := by
    intro h
    have hj0 : k ^ 4 - 1 - j ≠ 0 := fun h' => h (by rw [hldef, postLen, h', Nat.cast_zero,
      zero_mul])
    rw [hldef, postLen, ← hmdef]
    exact le_mul_of_one_le_left hm.le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0)
  have hne : t ≠ 0 ∨ l ≠ 0 := by
    by_contra h
    push Not at h
    have h1 : m = T := by
      rw [h.1, h.2] at hsum
      simpa using hsum
    have h2 : m < T := by
      rw [← hmk]
      exact div_lt_self hT (one_lt_pow₀ (by exact_mod_cast (show 1 < k by omega)) (by norm_num))
    exact h2.ne h1
  have hmT : m ≤ T := by linarith
  have hlT : l ≤ T := by linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hlr : (0 : ℝ) ≤ l := by exact_mod_cast hl
  have hmTr : (m : ℝ) ≤ T := by exact_mod_cast hmT
  have hlTr : (l : ℝ) ≤ T := by exact_mod_cast hlT
  unfold stepCost
  rw [← htdef, ← hldef, ← hmdef]
  rw [← hmdef] at hsm hlastk hmidk hfirstk
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = C2 * Real.sqrt m * Lg k := ⟨_, rfl⟩
  rw [← hEdef] at hsm hlastk
  obtain ⟨b0, hb0def⟩ : ∃ b0 : ℝ, b0 = 3 * m * E := ⟨_, rfl⟩
  obtain ⟨b1, hb1def⟩ : ∃ b1 : ℝ, b1 = b0 + 6 * l * E := ⟨_, rfl⟩
  have hE : 0 ≤ E := by
    have : 0 ≤ Lg k := by linarith
    rw [hEdef]
    positivity
  have hb00 : 0 ≤ b0 := by
    rw [hb0def]
    positivity
  have hb10 : 0 ≤ b1 := by
    rw [hb1def]
    positivity
  have hb1T : b1 ≤ 9 * (T : ℝ) * E := by
    have e : b1 = (3 * m + 6 * l) * E := by
      rw [hb1def, hb0def]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) hE
  have hb1le : b1 ≤ 1 := hb1T.trans hsm
  obtain ⟨S, hSm, hS0, hS1⟩ : ∃ S : MapData → MapData,
      MeasurePreserving S (lawAt μ l) (lawAt μ l) ∧ (l = 0 → S = id) ∧
        (l ≠ 0 → S = RoughPiece_shift b0 b1 E) := by
    by_cases h : l = 0
    · exact ⟨id, MeasurePreserving.id _, fun _ => rfl, fun h' => absurd h h'⟩
    refine ⟨RoughPiece_shift b0 b1 E, ?_, fun h' => absurd h' h, fun _ => rfl⟩
    have e : lawAt μ l = μ l := by
      unfold lawAt
      rw [ite_eq_right h]
    rw [e]
    exact ⟨RoughPiece_shift_meas hev _ _ _,
      RoughPiece_shift_law hev hL (lt_of_le_of_ne hl (Ne.symm h)) (by rw [hb1def]; ring)⟩
  have := RoughPiece_prob hL ht
  have := RoughPiece_prob hL hl
  have := hL.prob m hm
  have mpW := RoughPiece_law hgl hL t m l T ht hm hl hne hsum
  have mp1 : MeasurePreserving
      (fun ω : MapData × MapData × MapData × MapData => (ω.1, ω.2.1, ω.2.2.2))
      ((lawAt μ t).prod ((μ m).prod ((μ m).prod (lawAt μ l))))
      ((lawAt μ t).prod ((μ m).prod (lawAt μ l))) :=
    (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod measurePreserving_snd)
  have mp2 : MeasurePreserving
      (fun ω : MapData × MapData × MapData × MapData => (ω.1, ω.2.2.1, S ω.2.2.2))
      ((lawAt μ t).prod ((μ m).prod ((μ m).prod (lawAt μ l))))
      ((lawAt μ t).prod ((μ m).prod (lawAt μ l))) :=
    (MeasurePreserving.id _).prod
      (((MeasurePreserving.id _).prod hSm).comp measurePreserving_snd)
  have q4 : MeasurePreserving (fun ω : MapData × MapData × MapData × MapData => ω.2.2.2)
      ((lawAt μ t).prod ((μ m).prod ((μ m).prod (lawAt μ l)))) (lawAt μ l) :=
    measurePreserving_snd.comp (measurePreserving_snd.comp measurePreserving_snd)
  obtain ⟨Bad, hBad⟩ : ∃ Bad : Set (MapData × MapData × MapData × MapData), Bad =
      {ω | (t ≠ 0 ∧ ¬ GoodAt K k t ω.1) ∨ ¬ GoodAt K k m ω.2.1
        ∨ ¬ GoodAt K k m ω.2.2.1 ∨ (l ≠ 0 ∧ ¬ GoodAt K k l ω.2.2.2)
        ∨ ¬ GoodAt K k T (join3 t l ω.1 ω.2.1 ω.2.2.2)} := ⟨_, rfl⟩
  -- the measure of the exceptional set
  have hBadm : (lawAt μ t).prod ((μ m).prod ((μ m).prod (lawAt μ l))) Bad
      ≤ ENNReal.ofReal (5 * C0 * Real.exp (-(70 * Lg k))) := by
    set τ := ENNReal.ofReal (C0 * Real.exp (-(70 * Lg k))) with hτ
    have h1 : (lawAt μ t).prod ((μ m).prod ((μ m).prod (lawAt μ l)))
        {ω | t ≠ 0 ∧ ¬ GoodAt K k t ω.1} ≤ τ := by
      by_cases h : t = 0
      · simp [h]
      have e : lawAt μ t = μ t := by
        unfold lawAt
        rw [ite_eq_right h]
      refine (measure_mono (t := Prod.fst ⁻¹' {d | ¬ GoodAt K k t d})
        fun ω hω => hω.2).trans ((RoughPiece_pre measurePreserving_fst _).trans ?_)
      rw [e]
      exact htail k hk t (by rw [hmk]; exact hmt h) (by linarith)
    have h2 : (lawAt μ t).prod ((μ m).prod ((μ m).prod (lawAt μ l)))
        {ω | ¬ GoodAt K k m ω.2.1} ≤ τ :=
      (RoughPiece_pre (measurePreserving_fst.comp measurePreserving_snd)
        {d | ¬ GoodAt K k m d}).trans (htail k hk m hmk.le hmT)
    have h3 : (lawAt μ t).prod ((μ m).prod ((μ m).prod (lawAt μ l)))
        {ω | ¬ GoodAt K k m ω.2.2.1} ≤ τ :=
      (RoughPiece_pre (measurePreserving_fst.comp
        (measurePreserving_snd.comp measurePreserving_snd))
        {d | ¬ GoodAt K k m d}).trans (htail k hk m hmk.le hmT)
    have h4 : (lawAt μ t).prod ((μ m).prod ((μ m).prod (lawAt μ l)))
        {ω | l ≠ 0 ∧ ¬ GoodAt K k l ω.2.2.2} ≤ τ := by
      by_cases h : l = 0
      · simp [h]
      have e : lawAt μ l = μ l := by
        unfold lawAt
        rw [ite_eq_right h]
      refine (measure_mono (t := (fun ω => ω.2.2.2) ⁻¹' {d | ¬ GoodAt K k l d})
        fun ω hω => hω.2).trans ((RoughPiece_pre q4 _).trans ?_)
      rw [e]
      exact htail k hk l (by rw [hmk]; exact hml h) hlT
    have h5 : (lawAt μ t).prod ((μ m).prod ((μ m).prod (lawAt μ l)))
        {ω | ¬ GoodAt K k T (join3 t l ω.1 ω.2.1 ω.2.2.2)} ≤ τ :=
      (RoughPiece_pre (mpW.comp mp1) {d | ¬ GoodAt K k T d}).trans
        (htail k hk T (by rw [hmk]; exact hmT) le_rfl)
    have e : ENNReal.ofReal (5 * C0 * Real.exp (-(70 * Lg k))) = τ + (τ + (τ + (τ + τ))) := by
      rw [mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5), ENNReal.ofReal_ofNat, ← hτ]
      ring
    rw [e, hBad]
    refine (measure_union_le _ _).trans (add_le_add h1 ((measure_union_le _ _).trans
      (add_le_add h2 ((measure_union_le _ _).trans (add_le_add h3
        ((measure_union_le _ _).trans (add_le_add h4 h5)))))))
  -- the comparison of the two systems off the exceptional set
  have hcmp : ∀ᵐ ω ∂(lawAt μ t).prod ((μ m).prod ((μ m).prod (lawAt μ l))), ω ∉ Bad →
      ∀ a c : ℝ, |a| ≤ 1 → |c| ≤ 1 →
      ((join3 t l ω.1 ω.2.1 ω.2.2.2).ev a c).2 - 6 * E
        ≤ ((join3 t l ω.1 ω.2.2.1 (S ω.2.2.2)).ev a (c - b1)).2 := by
    have hgood : ∀ ω : MapData × MapData × MapData × MapData, ω ∉ Bad →
        (t ≠ 0 → GoodAt K k t ω.1) ∧ GoodAt K k m ω.2.1 ∧ GoodAt K k m ω.2.2.1 ∧
        (l ≠ 0 → GoodAt K k l ω.2.2.2) ∧
        GoodAt K k T (join3 t l ω.1 ω.2.1 ω.2.2.2) := by
      intro ω hω
      rw [hBad] at hω
      simp only [Set.mem_ofPred_eq, not_or, not_and, not_not] at hω
      exact hω
    by_cases hl0 : l = 0
    · have ht0 : t ≠ 0 := hne.resolve_right (not_not_intro hl0)
      have ht' : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have et : lawAt μ t = μ t := by
        unfold lawAt
        rw [ite_eq_right ht0]
      have q1 : MeasurePreserving (fun ω : MapData × MapData × MapData × MapData => (ω.1, ω.2.1))
          ((lawAt μ t).prod ((μ m).prod ((μ m).prod (lawAt μ l)))) ((lawAt μ t).prod (μ m)) :=
        (MeasurePreserving.id _).prod measurePreserving_fst
      have q2 : MeasurePreserving
          (fun ω : MapData × MapData × MapData × MapData => (ω.1, ω.2.2.1))
          ((lawAt μ t).prod ((μ m).prod ((μ m).prod (lawAt μ l)))) ((lawAt μ t).prod (μ m)) :=
        (MeasurePreserving.id _).prod (measurePreserving_fst.comp measurePreserving_snd)
      have hp2 := hP.path2 t m ht' hm
      have hg2 := hP.glue2 t m ht' hm
      rw [← et] at hp2 hg2
      filter_upwards [q1.quasiMeasurePreserving.ae hp2, q2.quasiMeasurePreserving.ae hg2]
        with ω hpath hglue hω a c ha' hc
      obtain ⟨g1, g2, g3, _, g5⟩ := hgood ω hω
      have e1 : join3 t l ω.1 ω.2.1 ω.2.2.2 = glue ω.1 ω.2.1 := by simp [join3, ht0, hl0]
      have e2 : join3 t l ω.1 ω.2.2.1 (S ω.2.2.2) = glue ω.1 ω.2.2.1 := by
        simp [join3, ht0, hl0]
      have e3 : b1 = b0 := by simp [hb1def, hl0]
      have htm : t + m = T := by rw [← hsum, hl0, add_zero]
      rw [e1] at g5
      rw [e1, e2, e3, hb0def]
      exact hlastk t (hmt ht0) htm.le ω.1 ω.2.1 ω.2.2.1 (g1 ht0) g2 g3 (by rw [htm]; exact g5)
        hpath hglue a c ha' hc
    have hl' : 0 < l := lt_of_le_of_ne hl (Ne.symm hl0)
    have el : lawAt μ l = μ l := by
      unfold lawAt
      rw [ite_eq_right hl0]
    have hreg := RoughPiece_ae_reg hL hl'
    rw [← el] at hreg
    by_cases ht0 : t = 0
    · have q1 : MeasurePreserving
          (fun ω : MapData × MapData × MapData × MapData => (ω.2.1, ω.2.2.2))
          ((lawAt μ t).prod ((μ m).prod ((μ m).prod (lawAt μ l)))) ((μ m).prod (lawAt μ l)) :=
        ((MeasurePreserving.id _).prod measurePreserving_snd).comp measurePreserving_snd
      have q2 : MeasurePreserving
          (fun ω : MapData × MapData × MapData × MapData => (ω.2.2.1, S ω.2.2.2))
          ((lawAt μ t).prod ((μ m).prod ((μ m).prod (lawAt μ l)))) ((μ m).prod (lawAt μ l)) :=
        ((MeasurePreserving.id _).prod hSm).comp
          (measurePreserving_snd.comp measurePreserving_snd)
      have hp2 := hP.path2 m l hm hl'
      have hg2 := hP.glue2 m l hm hl'
      rw [← el] at hp2 hg2
      filter_upwards [q1.quasiMeasurePreserving.ae hp2, q2.quasiMeasurePreserving.ae hg2,
        q4.quasiMeasurePreserving.ae hreg] with ω hpath hglue hr hω a c ha' hc
      obtain ⟨_, g2, g3, g4, g5⟩ := hgood ω hω
      have e1 : join3 t l ω.1 ω.2.1 ω.2.2.2 = glue ω.2.1 ω.2.2.2 := by simp [join3, ht0, hl0]
      have e2 : join3 t l ω.1 ω.2.2.1 (S ω.2.2.2) = glue ω.2.2.1 (S ω.2.2.2) := by
        simp [join3, ht0, hl0]
      have htm : m + l = T := by rw [← hsum, ht0, zero_add]
      rw [e1] at g5
      rw [e1, e2, hS1 hl0]
      rw [hS1 hl0] at hglue
      exact hfirstk l (hml hl0) htm ω.2.1 ω.2.2.1 ω.2.2.2 g2 g3 (g4 hl0) g5 hr E b0 b1 hEdef
        hb0def hb1def hpath hglue a c ha' hc
    have ht' : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have et : lawAt μ t = μ t := by
      unfold lawAt
      rw [ite_eq_right ht0]
    have hp3 := hP.path3 t m l ht' hm hl'
    have hg3 := hP.glue3 t m l ht' hm hl'
    rw [← et, ← el] at hp3 hg3
    filter_upwards [mp1.quasiMeasurePreserving.ae hp3, mp2.quasiMeasurePreserving.ae hg3,
      q4.quasiMeasurePreserving.ae hreg] with ω hpath hglue hr hω a c ha' hc
    obtain ⟨g1, g2, g3, g4, g5⟩ := hgood ω hω
    have e1 : join3 t l ω.1 ω.2.1 ω.2.2.2 = glue (glue ω.1 ω.2.1) ω.2.2.2 := by
      simp [join3, ht0, hl0]
    have e2 : join3 t l ω.1 ω.2.2.1 (S ω.2.2.2)
        = glue (glue ω.1 ω.2.2.1) (S ω.2.2.2) := by simp [join3, ht0, hl0]
    rw [e1] at g5
    rw [e1, e2, hS1 hl0]
    rw [hS1 hl0] at hglue
    exact hmidk t l (hmt ht0) (hml hl0) hsum ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 (g1 ht0) g2 g3 (g4 hl0) g5
      hr E b0 b1 hEdef hb0def hb1def hpath hglue a c ha' hc
  -- the variance estimate
  have hmom' : ∫⁻ x, RoughPiece_sup (join3 t l x.1 x.2.1 x.2.2) ^ 4
      ∂(lawAt μ t).prod ((μ m).prod (lawAt μ l)) ≤ ENNReal.ofReal Mr := by
    rw [← hMe]
    exact (mpW.lintegral_comp (RoughPiece_sup_meas.pow_const 4)).le
  have hYU : ∀ᵐ x ∂(lawAt μ t).prod ((μ m).prod (lawAt μ l)),
      |Yof δ (join3 t l x.1 x.2.1 x.2.2)|
        ≤ (RoughPiece_sup (join3 t l x.1 x.2.1 x.2.2)).toReal := by
    filter_upwards [mpW.quasiMeasurePreserving.ae hregT, mpW.quasiMeasurePreserving.ae hfinT]
      with x h1 h2
    exact RoughPiece_Y_abs hbelow h1 h2 hδ hδ1
  have hgoodY : ∀ᵐ ω ∂(lawAt μ t).prod ((μ m).prod ((μ m).prod (lawAt μ l))), ω ∉ Bad →
      Yof δ (join3 t l ω.1 ω.2.1 ω.2.2.2) - Yof δ (join3 t l ω.1 ω.2.2.1 (S ω.2.2.2))
        ≤ 6 * E + 2 * b1 / δ
          * (RoughPiece_sup (join3 t l ω.1 ω.2.2.1 (S ω.2.2.2))).toReal := by
    filter_upwards [hcmp, (mpW.comp mp1).quasiMeasurePreserving.ae hregT,
      (mpW.comp mp1).quasiMeasurePreserving.ae hfinT,
      (mpW.comp mp2).quasiMeasurePreserving.ae hregT,
      (mpW.comp mp2).quasiMeasurePreserving.ae hfinT] with ω h a1 a2 a3 a4 hω
    exact RoughPiece_Y_diff hev hbelow a1 a3 a2 a4 hδ hδ1 hb10 hb1le (h hω)
  refine (RoughPiece_core (lawAt μ t) (μ m) (lawAt μ l)
    (fun x => Yof δ (join3 t l x.1 x.2.1 x.2.2))
    (fun x => RoughPiece_sup (join3 t l x.1 x.2.1 x.2.2))
    ((RoughPiece_Y_meas hev δ).comp mpW.measurable) (RoughPiece_sup_meas.comp mpW.measurable)
    S hSm (ENNReal.ofReal Mr) ENNReal.ofReal_ne_top hmom' hYU (6 * E) (2 * b1 / δ)
    (by positivity) (by positivity) (ENNReal.ofReal (Real.exp (35 * Lg k)))
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top Bad hgoodY).trans ?_
  have h2 : ENNReal.ofReal (2 * (2 * b1 / δ) ^ 2) * (1 + ENNReal.ofReal Mr)
      = ENNReal.ofReal (2 * (2 * b1 / δ) ^ 2 * (1 + Mr)) := by
    rw [ENNReal.ofReal_mul (show 0 ≤ 2 * (2 * b1 / δ) ^ 2 by positivity),
      ENNReal.ofReal_add zero_le_one hMr0, ENNReal.ofReal_one]
  have h3 : ENNReal.ofReal (Real.exp (35 * Lg k))
      * (lawAt μ t).prod ((μ m).prod ((μ m).prod (lawAt μ l))) Bad
      ≤ ENNReal.ofReal (5 * C0 * Real.exp (-(35 * Lg k))) := by
    refine (mul_le_mul_right hBadm _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    have : Real.exp (35 * Lg k) * Real.exp (-(70 * Lg k)) = Real.exp (-(35 * Lg k)) := by
      rw [← Real.exp_add]
      ring_nf
    linear_combination (5 * C0) * this
  have h4 : (ENNReal.ofReal (Real.exp (35 * Lg k)))⁻¹ * (32 * ENNReal.ofReal Mr)
      = ENNReal.ofReal (Real.exp (-(35 * Lg k)) * (32 * Mr)) := by
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg,
      ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 32),
      ENNReal.ofReal_ofNat]
  rw [h2, h4]
  refine (mul_le_mul_right (add_le_add (add_le_add le_rfl h3) le_rfl) 2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have hexp : Real.exp (-(35 * Lg k)) ≤ (m : ℝ) * Lg k ^ 2 / T := by
    have h1 : Real.exp (-(35 * Lg k)) ≤ Real.exp (-Lg k) := Real.exp_le_exp.mpr (by linarith)
    have e : Real.exp (-Lg k) = (m : ℝ) / T := by
      have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
      rw [Real.exp_neg, Lg, Real.exp_log (by positivity), ← hmk]
      push_cast
      field_simp
    rw [e] at h1
    exact h1.trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right hmr.le (one_le_pow₀ hΛ)) hTr.le)
  have hE2 : E ^ 2 = C2 ^ 2 * ((m : ℝ) * Lg k ^ 2) := by
    rw [hEdef, mul_pow, mul_pow, Real.sq_sqrt hmr.le]
    ring
  exact RoughPiece_num hC0 hMr0 hTr hδ hE2 hb10 hb1T hexp

end ArwHyper.Variance
