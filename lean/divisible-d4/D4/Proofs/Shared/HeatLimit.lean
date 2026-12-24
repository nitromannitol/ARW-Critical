-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
The two analytic steps of Lemma lem:heat which existence, stability and measurability share
(l.800-815): the successive formulas with the last `ε` omitted, with a measurable dependence on a
parameter, and the limit of solutions along a subsequence.
-/
import D4.Pieces.Heat
import Mathlib.MeasureTheory.Measure.SeparableMeasure

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology

namespace D4

/-! ### Measurability -/

theorem heatLimit_measurable_kernel :
    Measurable fun q : ℝ × E4 × E4 => heatKernelBM 4 q.1 q.2.1 q.2.2 := by
  unfold heatKernelBM
  fun_prop

theorem heatLimit_kernel_nonneg {t : ℝ} (ht : 0 < t) (x y : E4) : 0 ≤ heatKernelBM 4 t x y := by
  unfold heatKernelBM
  refine mul_nonneg (Real.rpow_nonneg ?_ _) (Real.exp_pos _).le
  have := Real.pi_pos
  positivity

theorem heatLimit_measurable_src {β : Type*} [MeasurableSpace β] (g : β → E4 → ℝ → ℝ)
    (y : β → E4) (v : β → ℝ≥0∞) (hg : Measurable fun q : β × ℝ => g q.1 (y q.1) q.2)
    (hv : Measurable v) : Measurable fun a => srcVal (g a) (y a) (v a) := by
  have h : Measurable fun a => g a (y a) (v a).toReal :=
    Measurable.comp (f := fun a => (a, (v a).toReal)) hg
      (measurable_id.prodMk hv.ennreal_toReal)
  have hs : MeasurableSet {a | v a = ∞} := measurableSet_eq_fun hv measurable_const
  unfold srcVal
  exact Measurable.ite (p := fun a => v a = ∞) hs measurable_const h.ennreal_ofReal

/-! ### The formula with the last `ε` omitted -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The right side of the formula, ages at least `ε`, for the data at the parameter `ω`. -/
noncomputable def heatLimitStep (κ : Kernel Ω E4) (g : Ω → E4 → ℝ → ℝ) (ε : ℝ)
    (w : Ω → ℝ → E4 → ℝ≥0∞) (ω : Ω) (t : ℝ) (x : E4) : ℝ≥0∞ :=
  ∫⁻ r in Set.Ioo 0 (t - ε), ∫⁻ y,
    ENNReal.ofReal (heatKernelBM 4 (t - r) x y) * srcVal (g ω) y (w ω r y) ∂(κ ω)

theorem heatLimit_measurable_step (κ : Kernel Ω E4) [IsSFiniteKernel κ] (g : Ω → E4 → ℝ → ℝ)
    (hg : Measurable fun q : Ω × E4 × ℝ => g q.1 q.2.1 q.2.2) (ε : ℝ)
    (w : Ω → ℝ → E4 → ℝ≥0∞)
    (hw : Measurable fun q : Ω × ℝ × E4 => w q.1 q.2.1 q.2.2) :
    Measurable fun q : Ω × ℝ × E4 => heatLimitStep κ g ε w q.1 q.2.1 q.2.2 := by
  set S : Set ((Ω × ℝ × E4) × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1.2.1 - ε} with hS
  have hSm : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd ((measurable_fst.snd.fst).sub_const ε))
  have hk : Measurable fun a : ((Ω × ℝ × E4) × ℝ) × E4 =>
      ENNReal.ofReal (heatKernelBM 4 (a.1.1.2.1 - a.1.2) a.1.1.2.2 a.2) := by
    have h : Measurable fun a : ((Ω × ℝ × E4) × ℝ) × E4 =>
        (a.1.1.2.1 - a.1.2, a.1.1.2.2, a.2) := by fun_prop
    exact (Measurable.comp (g := fun q : ℝ × E4 × E4 => heatKernelBM 4 q.1 q.2.1 q.2.2)
      heatLimit_measurable_kernel h).ennreal_ofReal
  have hsv : Measurable fun a : ((Ω × ℝ × E4) × ℝ) × E4 =>
      srcVal (g a.1.1.1) a.2 (w a.1.1.1 a.1.2 a.2) := by
    have h1 : Measurable fun q : (((Ω × ℝ × E4) × ℝ) × E4) × ℝ =>
        (q.1.1.1.1, q.1.2, q.2) := by fun_prop
    have h2 : Measurable fun a : ((Ω × ℝ × E4) × ℝ) × E4 => (a.1.1.1, a.1.2, a.2) := by
      fun_prop
    exact heatLimit_measurable_src (fun a : ((Ω × ℝ × E4) × ℝ) × E4 => g a.1.1.1)
      (fun a => a.2) (fun a => w a.1.1.1 a.1.2 a.2)
      (Measurable.comp (g := fun q : Ω × E4 × ℝ => g q.1 q.2.1 q.2.2) hg h1)
      (Measurable.comp (g := fun q : Ω × ℝ × E4 => w q.1 q.2.1 q.2.2) hw h2)
  obtain ⟨F, hF⟩ : ∃ F : (Ω × ℝ × E4) × ℝ → E4 → ℝ≥0∞, F = fun p y =>
      ENNReal.ofReal (heatKernelBM 4 (p.1.2.1 - p.2) p.1.2.2 y) *
        srcVal (g p.1.1) y (w p.1.1 p.2 y) := ⟨_, rfl⟩
  have hFm : Measurable (Function.uncurry F) := by
    have e : Function.uncurry F = fun a : ((Ω × ℝ × E4) × ℝ) × E4 =>
        ENNReal.ofReal (heatKernelBM 4 (a.1.1.2.1 - a.1.2) a.1.1.2.2 a.2) *
          srcVal (g a.1.1.1) a.2 (w a.1.1.1 a.1.2 a.2) := by
      rw [hF]; rfl
    rw [e]
    exact hk.mul hsv
  have hinner : Measurable fun p : (Ω × ℝ × E4) × ℝ => ∫⁻ y, F p y ∂(κ p.1.1) := by
    have := Measurable.lintegral_kernel_prod_right
      (κ := κ.comap (fun p : (Ω × ℝ × E4) × ℝ => p.1.1) measurable_fst.fst) hFm
    simpa [Kernel.comap_apply] using this
  have e : (fun q : Ω × ℝ × E4 => heatLimitStep κ g ε w q.1 q.2.1 q.2.2) =
      fun q => ∫⁻ r, S.indicator (fun p => ∫⁻ y, F p y ∂(κ p.1.1)) (q, r) := by
    funext q
    unfold heatLimitStep
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun r => ?_
    simp only [Set.indicator_apply, Set.mem_Ioo, hS, Set.mem_ofPred_eq, hF]
  rw [e]
  exact (hinner.indicator hSm).lintegral_prod_right'

/-- The successive formulas: a jointly measurable solution of the formula with the ages below `ε`
omitted. -/
theorem heatLimit_cut (κ : Kernel Ω E4) [IsSFiniteKernel κ] (g : Ω → E4 → ℝ → ℝ)
    (hg : Measurable fun q : Ω × E4 × ℝ => g q.1 q.2.1 q.2.2) (ε : ℝ) (hε : 0 < ε) :
    ∃ u : Ω → ℝ → E4 → ℝ≥0∞, (Measurable fun q : Ω × ℝ × E4 => u q.1 q.2.1 q.2.2) ∧
      ∀ ω t x, u ω t x = heatLimitStep κ g ε u ω t x := by
  set w : ℕ → Ω → ℝ → E4 → ℝ≥0∞ := fun n => (heatLimitStep κ g ε)^[n] 0 with hw
  have hsucc : ∀ n, w (n + 1) = heatLimitStep κ g ε (w n) := fun n =>
    Function.iterate_succ_apply' _ _ _
  have hm : ∀ n, Measurable fun q : Ω × ℝ × E4 => w n q.1 q.2.1 q.2.2 := by
    intro n
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      rw [hsucc]
      exact heatLimit_measurable_step κ g hg ε _ ih
  have hcongr : ∀ (w1 w2 : Ω → ℝ → E4 → ℝ≥0∞) ω t x,
      (∀ r, 0 < r → r < t - ε → ∀ y, w1 ω r y = w2 ω r y) →
      heatLimitStep κ g ε w1 ω t x = heatLimitStep κ g ε w2 ω t x := by
    intro w1 w2 ω t x h
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    exact lintegral_congr fun y => by rw [h r hr.1 hr.2 y]
  have hstab : ∀ n m : ℕ, n ≤ m → ∀ ω t, t ≤ n * ε → ∀ x, w m ω t x = w n ω t x := by
    intro n
    induction n with
    | zero =>
      intro m _ ω t ht x
      have ht0 : t ≤ 0 := by simpa using ht
      have he : Set.Ioo (0 : ℝ) (t - ε) = ∅ := Set.Ioo_eq_empty (by linarith)
      cases m with
      | zero => rfl
      | succ m =>
        rw [hsucc]
        unfold heatLimitStep
        rw [he, Measure.restrict_empty, lintegral_zero_measure]
        rfl
    | succ n ih =>
      intro m hm' ω t ht x
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [hsucc, hsucc]
      refine hcongr _ _ ω t x fun r _ hr y => ?_
      refine ih m (by omega) ω r ?_ y
      push_cast at ht
      linarith
  set N : ℝ → ℕ := fun t => ⌈t / ε⌉₊ with hN
  have hNt : ∀ t, t ≤ N t * ε := fun t => (div_le_iff₀ hε).1 (Nat.le_ceil _)
  refine ⟨fun ω t x => w (N t) ω t x, ?_, fun ω t x => ?_⟩
  · have : Measurable fun p : ℕ × (Ω × ℝ × E4) => w p.1 p.2.1 p.2.2.1 p.2.2.2 :=
      measurable_from_prod_countable_right fun n => hm n
    have hNm : Measurable fun q : Ω × ℝ × E4 => N q.2.1 :=
      Nat.measurable_ceil.comp (measurable_snd.fst.div_const ε)
    exact this.comp (hNm.prodMk measurable_id)
  · show w (N t) ω t x = _
    rw [← hstab (N t) (N t + 1) (Nat.le_succ _) ω t (hNt t) x, hsucc]
    refine hcongr _ _ ω t x fun r _ hr y => ?_
    have hrt : N r ≤ N t :=
      Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hε.le)
    exact hstab (N r) (N t) hrt ω r (hNt r) y

/-! ### The limit along a subsequence -/

/-- Uniformly bounded functions have a subsequence whose integrals against every integrable
function converge (a diagonal subsequence on a dense sequence in `L¹`). -/
theorem heatLimit_compact {α : Type*} [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α]
    (μ : Measure α) [SFinite μ] (q : ℕ → α → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ n, AEStronglyMeasurable (q n) μ) (hb : ∀ n x, |q n x| ≤ C) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ f : α → ℝ, Integrable f μ →
      ∃ l : ℝ, Tendsto (fun j => ∫ x, q (k j) x * f x ∂μ) atTop (𝓝 l) := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  set F : ℕ → Lp ℝ 1 μ := TopologicalSpace.denseSeq (Lp ℝ 1 μ) with hF
  have hint : ∀ n (f : α → ℝ), Integrable f μ → Integrable (fun x => q n x * f x) μ :=
    fun n f hf => hf.bdd_mul (hm n)
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb n x)
  have hdiff : ∀ n (f h : α → ℝ), Integrable f μ → Integrable h μ →
      |(∫ x, q n x * f x ∂μ) - ∫ x, q n x * h x ∂μ| ≤ C * ∫ x, |f x - h x| ∂μ := by
    intro n f h hf hh
    rw [← integral_sub (hint n f hf) (hint n h hh), ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans
      (integral_mono ((hint n f hf).sub (hint n h hh)).abs ((hf.sub hh).abs.const_mul C)
        fun x => ?_)
    show |q n x * f x - q n x * h x| ≤ C * |f x - h x|
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (hb n x) (abs_nonneg _)
  set a : ℕ → ℕ → ℝ := fun n m => ∫ x, q n x * F m x ∂μ with ha
  set box : Set (ℕ → ℝ) := Set.univ.pi fun m =>
    Set.Icc (-(C * ∫ x, |F m x| ∂μ)) (C * ∫ x, |F m x| ∂μ) with hbox
  have hcomp : IsCompact box := isCompact_univ_pi fun m => isCompact_Icc
  have hmem : ∀ n, a n ∈ box := by
    intro n m _
    have h := hdiff n (F m) 0 (L1.integrable_coeFn (F m)) (integrable_zero _ _ _)
    simp only [Pi.zero_apply, mul_zero, integral_zero, sub_zero] at h
    exact abs_le.1 h
  obtain ⟨l, _, k, hk, hlim⟩ := hcomp.tendsto_subseq hmem
  refine ⟨k, hk, fun f hf => cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun e he => ?_)⟩
  have hden := TopologicalSpace.denseRange_denseSeq (Lp ℝ 1 μ)
  set fL : Lp ℝ 1 μ := (memLp_one_iff_integrable.2 hf).toLp f with hfL
  have hC1 : 0 < C + 1 := by linarith
  obtain ⟨m, hm'⟩ := hden.exists_dist_lt fL (show 0 < e / (4 * (C + 1)) by positivity)
  have hfm : Integrable (F m) μ := L1.integrable_coeFn (F m)
  have hd : ∫ x, |f x - F m x| ∂μ = dist fL (F m) := by
    rw [dist_eq_norm, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub fL (F m), (memLp_one_iff_integrable.2 hf).coeFn_toLp]
      with x h1 h2
    rw [h1, Pi.sub_apply, hfL, h2, Real.norm_eq_abs]
  have hsmall : C * ∫ x, |f x - F m x| ∂μ ≤ e / 4 := by
    rw [hd, hF]
    refine (mul_le_mul (le_add_of_nonneg_right zero_le_one) hm'.le dist_nonneg hC1.le).trans
      (le_of_eq ?_)
    field_simp
  have hcau : CauchySeq fun j => a (k j) m :=
    ((tendsto_pi_nhds.1 hlim) m).cauchySeq
  obtain ⟨J, hJ⟩ := Metric.cauchySeq_iff.1 hcau (e / 4) (by positivity)
  refine ⟨J, fun i hi j hj => ?_⟩
  have h1 := hdiff (k i) f (F m) hf hfm
  have h2 := hdiff (k j) f (F m) hf hfm
  have h3 := hJ i hi j hj
  rw [Real.dist_eq] at h3 ⊢
  simp only [ha] at h3
  rw [abs_le] at h1 h2
  rw [abs_lt] at h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- The kernel of the formula with its weight, as a function of the age and the point. -/
noncomputable def heatLimitTest (k : ℕ) (t ε : ℝ) (x : E4) (p : ℝ × E4) : ℝ :=
  (Set.Iio (t - ε)).indicator
    (fun r => heatKernelBM 4 (t - r) x p.2 * (1 + ‖p.2‖) ^ k) p.1

theorem heatLimit_test_nonneg (k : ℕ) (t ε : ℝ) (hε : 0 ≤ ε) (x : E4) (p : ℝ × E4) :
    0 ≤ heatLimitTest k t ε x p := by
  refine Set.indicator_nonneg (fun r hr => mul_nonneg ?_ (by positivity)) _
  have : r < t - ε := hr
  exact heatLimit_kernel_nonneg (by linarith) _ _

theorem heatLimit_test_measurable (k : ℕ) (t ε : ℝ) (x : E4) :
    Measurable (heatLimitTest k t ε x) := by
  have e : heatLimitTest k t ε x = {p : ℝ × E4 | p.1 < t - ε}.indicator
      (fun p => heatKernelBM 4 (t - p.1) x p.2 * (1 + ‖p.2‖) ^ k) := by
    funext p
    simp [heatLimitTest, Set.indicator_apply]
  rw [e]
  refine Measurable.indicator (Measurable.mul ?_ (by fun_prop))
    (measurableSet_lt measurable_fst measurable_const)
  exact heatLimit_measurable_kernel.comp
    ((measurable_const.sub measurable_fst).prodMk (measurable_const.prodMk measurable_snd))

/-- At a point of finite potentials the kernel is integrable. -/
theorem heatLimit_test_integrable (μ : Measure E4) [SFinite μ] (x : E4) (hx : FinitePot μ x)
    (k : ℕ) (t : ℝ) :
    Integrable (heatLimitTest k t 0 x) ((volume.restrict (Set.Ioi (0 : ℝ))).prod μ) := by
  refine ⟨(heatLimit_test_measurable k t 0 x).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall (heatLimit_test_nonneg k t 0 le_rfl x))]
  rw [lintegral_prod _ (heatLimit_test_measurable k t 0 x).ennreal_ofReal.aemeasurable]
  have e : (∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ y, ENNReal.ofReal (heatLimitTest k t 0 x (r, y)) ∂μ) =
      ∫⁻ r in Set.Ioo 0 t, ∫⁻ y,
        ENNReal.ofReal (heatKernelBM 4 (t - r) x y * (1 + ‖y‖) ^ k) ∂μ := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun r => ?_
    by_cases h0 : 0 < r
    · by_cases h1 : r < t
      · simp [heatLimitTest, Set.indicator_apply, h0, h1]
      · simp [heatLimitTest, Set.indicator_apply, h0, h1]
    · simp [h0]
  rw [e]
  rcases le_or_gt t 0 with ht | ht
  · rw [Set.Ioo_eq_empty (not_lt.2 ht)]
    simp
  set G : ℝ → ℝ≥0∞ := fun s => ∫⁻ y,
    ENNReal.ofReal (heatKernelBM 4 s x y * (1 + ‖y‖) ^ k) ∂μ with hG
  have hflip : (∫⁻ r in Set.Ioo 0 t, G (t - r)) = ∫⁻ s in Set.Ioo 0 t, G s := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_sub_left_eq_self ((Set.Ioo 0 t).indicator G) t]
    refine lintegral_congr fun r => ?_
    have : t - r ∈ Set.Ioo 0 t ↔ r ∈ Set.Ioo 0 t := by
      simp only [Set.mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    simp only [Set.indicator_apply, this]
  change (∫⁻ r in Set.Ioo 0 t, G (t - r)) < ∞
  rw [hflip]
  have hle : ∀ s ∈ Set.Ioo 0 t, G s ≤ ENNReal.ofReal (2 ^ k) *
      ∫⁻ y, ENNReal.ofReal (heatKernelBM 4 s x y * (1 + ‖y‖ ^ 2) ^ k) ∂μ := by
    intro s hs
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 + ‖y‖ ≤ 2 * (1 + ‖y‖ ^ 2) := by nlinarith [sq_nonneg (‖y‖ - 1)]
    have h2 := pow_le_pow_left₀ (by positivity) h1 k
    rw [mul_pow] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (heatLimit_kernel_nonneg hs.1 x y)
    linarith
  refine (setLIntegral_mono' measurableSet_Ioo hle).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hx t ht k)

/-- Solutions of the formula with ages below `ε j → 0` omitted, with sources which converge,
have a subsequence converging at the points of finite potentials to a solution. -/
theorem heatLimit_limit (μ : Measure E4) (hμ : GoodMeasure μ)
    (hfin : ∀ᵐ y ∂μ, FinitePot μ y)
    (g : ℕ → E4 → ℝ → ℝ) (gl : E4 → ℝ → ℝ) (hg : ∀ j, IsSource (g j)) (hgl : IsSource gl)
    (C : ℝ) (k : ℕ) (hC : ∀ j y v, 0 ≤ v → g j y v ≤ C * (1 + ‖y‖) ^ k)
    (hconv : ∀ᵐ y ∂μ, ∀ V : ℝ,
      TendstoUniformlyOn (fun j v => g j y v) (gl y) atTop (Set.Icc 0 V))
    (ε : ℕ → ℝ) (hε : ∀ j, 0 ≤ ε j) (hε0 : Tendsto ε atTop (𝓝 0))
    (v : ℕ → ℝ → E4 → ℝ≥0∞) (hv : ∀ j, Measurable (Function.uncurry (v j)))
    (heq : ∀ j t x, v j t x = ∫⁻ r in Set.Ioo 0 (t - ε j), ∫⁻ y,
      ENNReal.ofReal (heatKernelBM 4 (t - r) x y) * srcVal (g j) y (v j r y) ∂μ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : ℝ → E4 → ℝ≥0∞, Solves μ gl w ∧
      ∀ t x, FinitePot μ x → w t x ≠ ∞ ∧ (∀ j, v j t x ≠ ∞) ∧
        Tendsto (fun i => (v (φ i) t x).toReal) atTop (𝓝 (w t x).toReal) := by
  have := hμ.1
  set lam : Measure (ℝ × E4) := (volume.restrict (Set.Ioi (0 : ℝ))).prod μ with hlam
  set B : E4 → ℝ := fun y => (1 + ‖y‖) ^ k with hB
  have hB0 : ∀ y, 0 < B y := fun y => by positivity
  set C0 : ℝ := max C 0 with hC0
  set q : ℕ → ℝ × E4 → ℝ := fun j p => (srcVal (g j) p.2 (v j p.1 p.2)).toReal / B p.2 with hq
  have hgm : ∀ j, Measurable fun a : (ℝ × E4) × ℝ => g j a.1.2 a.2 := fun j =>
    (hg j).measurable.comp (measurable_fst.snd.prodMk measurable_snd)
  have hsm : ∀ j, Measurable fun p : ℝ × E4 => srcVal (g j) p.2 (v j p.1 p.2) := fun j =>
    heatLimit_measurable_src (fun _ : ℝ × E4 => g j) (fun p => p.2) (fun p => v j p.1 p.2)
      (hgm j) (hv j)
  have hqm : ∀ j, Measurable (q j) := fun j =>
    (hsm j).ennreal_toReal.div (by fun_prop)
  have hsrc : ∀ j y (a : ℝ≥0∞), srcVal (g j) y a ≤ ENNReal.ofReal (C0 * B y) := by
    intro j y a
    unfold srcVal
    split
    · exact zero_le
    · refine ENNReal.ofReal_le_ofReal ((hC j y _ ENNReal.toReal_nonneg).trans ?_)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hB0 y).le
  have hsrc' : ∀ j y (a : ℝ≥0∞), srcVal (g j) y a ≠ ∞ := fun j y a =>
    ((hsrc j y a).trans_lt ENNReal.ofReal_lt_top).ne
  have hqb : ∀ j p, |q j p| ≤ C0 := by
    intro j p
    have h0 : 0 ≤ q j p := div_nonneg ENNReal.toReal_nonneg (hB0 _).le
    rw [abs_of_nonneg h0, hq]
    simp only
    rw [div_le_iff₀ (hB0 _)]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (le_max_right _ _) (hB0 _).le) (hsrc _ _ _)
  -- the formula as an integral against `lam`
  have hform : ∀ j t x, v j t x =
      ∫⁻ p, ENNReal.ofReal (q j p * heatLimitTest k t (ε j) x p) ∂lam := by
    intro j t x
    have hm : Measurable fun p => ENNReal.ofReal (q j p * heatLimitTest k t (ε j) x p) :=
      ((hqm j).mul (heatLimit_test_measurable _ _ _ _)).ennreal_ofReal
    rw [heq, hlam, lintegral_prod _ hm.aemeasurable,
      ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r => ?_
    by_cases h0 : 0 < r
    · by_cases h1 : r < t - ε j
      · rw [Set.indicator_of_mem (show r ∈ Set.Ioo 0 (t - ε j) from ⟨h0, h1⟩),
          Set.indicator_of_mem (show r ∈ Set.Ioi (0 : ℝ) from h0)]
        refine lintegral_congr fun y => ?_
        have hp : 0 ≤ heatKernelBM 4 (t - r) x y :=
          heatLimit_kernel_nonneg (by have := hε j; linarith) x y
        have e : q j (r, y) * heatLimitTest k t (ε j) x (r, y) =
            heatKernelBM 4 (t - r) x y * (srcVal (g j) y (v j r y)).toReal := by
          have hb : B y ≠ 0 := (hB0 y).ne'
          simp only [hq, heatLimitTest, Set.indicator_of_mem (show r ∈ Set.Iio (t - ε j) from h1)]
          change _ / B y * (_ * B y) = _
          field_simp
        rw [e, ENNReal.ofReal_mul hp, ENNReal.ofReal_toReal (hsrc' _ _ _)]
      · rw [Set.indicator_of_notMem (fun h => h1 h.2),
          Set.indicator_of_mem (show r ∈ Set.Ioi (0 : ℝ) from h0)]
        simp [heatLimitTest, h1]
    · rw [Set.indicator_of_notMem (fun h => h0 h.1),
        Set.indicator_of_notMem (show r ∉ Set.Ioi (0 : ℝ) from h0)]
  have hnn : ∀ j t x p, 0 ≤ q j p * heatLimitTest k t (ε j) x p := fun j t x p =>
    mul_nonneg (div_nonneg ENNReal.toReal_nonneg (hB0 _).le)
      (heatLimit_test_nonneg _ _ _ (hε j) _ _)
  have hreal : ∀ j t x, (v j t x).toReal = ∫ p, q j p * heatLimitTest k t (ε j) x p ∂lam := by
    intro j t x
    rw [hform, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hnn j t x))
      ((hqm j).mul (heatLimit_test_measurable _ _ _ _)).aestronglyMeasurable]
  have hle : ∀ j t x p, heatLimitTest k t (ε j) x p ≤ heatLimitTest k t 0 x p := by
    intro j t x p
    unfold heatLimitTest
    rw [sub_zero]
    by_cases h : p.1 < t - ε j
    · have h' : p.1 < t := by have := hε j; linarith
      rw [Set.indicator_of_mem (show p.1 ∈ Set.Iio (t - ε j) from h),
        Set.indicator_of_mem (show p.1 ∈ Set.Iio t from h')]
    · rw [Set.indicator_of_notMem (show p.1 ∉ Set.Iio (t - ε j) from h)]
      refine Set.indicator_nonneg (fun r hr => mul_nonneg ?_ (by positivity)) _
      have : r < t := hr
      exact heatLimit_kernel_nonneg (by linarith) _ _
  have hqint : ∀ j t x ε', 0 ≤ ε' → Integrable (heatLimitTest k t 0 x) lam →
      Integrable (fun p => q j p * heatLimitTest k t ε' x p) lam := by
    intro j t x ε' hε' hf
    have hf' : Integrable (heatLimitTest k t ε' x) lam := by
      refine hf.mono' (heatLimit_test_measurable _ _ _ _).aestronglyMeasurable
        (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (heatLimit_test_nonneg _ _ _ hε' _ _)]
      unfold heatLimitTest
      rw [sub_zero]
      by_cases h : p.1 < t - ε'
      · have h' : p.1 < t := by linarith
        rw [Set.indicator_of_mem (show p.1 ∈ Set.Iio (t - ε') from h),
          Set.indicator_of_mem (show p.1 ∈ Set.Iio t from h')]
      · rw [Set.indicator_of_notMem (show p.1 ∉ Set.Iio (t - ε') from h)]
        refine Set.indicator_nonneg (fun r hr => mul_nonneg ?_ (by positivity)) _
        have : r < t := hr
        exact heatLimit_kernel_nonneg (by linarith) _ _
    exact hf'.bdd_mul (hqm j).aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hqb j p)
  obtain ⟨φ, hφ, hcpt⟩ := heatLimit_compact lam q C0 (le_max_right _ _)
    (fun j => (hqm j).aestronglyMeasurable) hqb
  set L : ℝ → E4 → ℝ := fun t x => liminf (fun i => (v (φ i) t x).toReal) atTop with hL
  have hLm : Measurable fun a : ℝ × E4 => L a.1 a.2 :=
    Measurable.liminf fun i => (hv (φ i)).ennreal_toReal
  have hlimL : ∀ t x, FinitePot μ x →
      Tendsto (fun i => (v (φ i) t x).toReal) atTop (𝓝 (L t x)) := by
    intro t x hx
    have hf := heatLimit_test_integrable μ x hx k t
    obtain ⟨l, hl⟩ := hcpt _ hf
    have hrest : Tendsto (fun i => ∫ p, q (φ i) p *
        (heatLimitTest k t 0 x p - heatLimitTest k t (ε (φ i)) x p) ∂lam) atTop (𝓝 0) := by
      have h0 : Tendsto (fun i => ∫ p, C0 *
          (heatLimitTest k t 0 x p - heatLimitTest k t (ε (φ i)) x p) ∂lam) atTop
          (𝓝 (∫ _, (0 : ℝ) ∂lam)) := by
        refine tendsto_integral_of_dominated_convergence (fun p => C0 * heatLimitTest k t 0 x p)
          (fun i => (((heatLimit_test_measurable _ _ _ _).sub
            (heatLimit_test_measurable _ _ _ _)).const_mul C0).aestronglyMeasurable)
          (hf.const_mul C0) (fun i => Eventually.of_forall fun p => ?_)
          (Eventually.of_forall fun p => ?_)
        · have h1 := hle (φ i) t x p
          have h2 := heatLimit_test_nonneg k t (ε (φ i)) (hε _) x p
          rw [Real.norm_eq_abs, abs_of_nonneg
            (mul_nonneg (le_max_right _ _) (sub_nonneg.2 h1))]
          exact mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
        · have hev : ∀ᶠ i in atTop,
              heatLimitTest k t (ε (φ i)) x p = heatLimitTest k t 0 x p := by
            by_cases h : p.1 < t
            · have : ∀ᶠ i in atTop, ε (φ i) < t - p.1 :=
                (hε0.comp hφ.tendsto_atTop).eventually_lt_const (by linarith)
              filter_upwards [this] with i hi
              have h1 : p.1 < t - ε (φ i) := by linarith
              unfold heatLimitTest
              rw [sub_zero, Set.indicator_of_mem (show p.1 ∈ Set.Iio (t - ε (φ i)) from h1),
                Set.indicator_of_mem (show p.1 ∈ Set.Iio t from h)]
            · refine Eventually.of_forall fun i => ?_
              have h1 : ¬p.1 < t - ε (φ i) := by have := hε (φ i); intro; linarith
              unfold heatLimitTest
              rw [sub_zero, Set.indicator_of_notMem (show p.1 ∉ Set.Iio (t - ε (φ i)) from h1),
                Set.indicator_of_notMem (show p.1 ∉ Set.Iio t from h)]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev] with i hi
          rw [hi, sub_self, mul_zero]
      rw [integral_zero] at h0
      refine squeeze_zero (fun i => integral_nonneg fun p => ?_) (fun i => ?_) h0
      · exact mul_nonneg (div_nonneg ENNReal.toReal_nonneg (hB0 _).le)
          (sub_nonneg.2 (hle _ _ _ _))
      · have hi1 := hqint (φ i) t x 0 le_rfl hf
        have hi2 := hqint (φ i) t x (ε (φ i)) (hε _) hf
        have hf' : Integrable (heatLimitTest k t (ε (φ i)) x) lam :=
          hf.mono' (heatLimit_test_measurable _ _ _ _).aestronglyMeasurable
            (Eventually.of_forall fun p => by
              rw [Real.norm_eq_abs, abs_of_nonneg (heatLimit_test_nonneg _ _ _ (hε _) _ _)]
              exact hle _ _ _ _)
        refine integral_mono ?_ ((hf.sub hf').const_mul C0) fun p => ?_
        · exact (hi1.sub hi2).congr (Eventually.of_forall fun p => by
            simp only [Pi.sub_apply, mul_sub])
        · exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hqb _ _))
            (sub_nonneg.2 (hle _ _ _ _))
    have hlim : Tendsto (fun i => (v (φ i) t x).toReal) atTop (𝓝 l) := by
      have h := hl.sub hrest
      rw [sub_zero] at h
      refine h.congr fun i => ?_
      have hi1 := hqint (φ i) t x 0 le_rfl hf
      have hi2 := hqint (φ i) t x (ε (φ i)) (hε _) hf
      rw [hreal]
      simp only [mul_sub]
      rw [integral_sub hi1 hi2]
      ring
    have e : L t x = l := hlim.liminf_eq
    rw [e]; exact hlim
  have hvfin : ∀ j t x, FinitePot μ x → v j t x ≠ ∞ := by
    intro j t x hx
    have hf := heatLimit_test_integrable μ x hx k t
    have hi := hqint j t x (ε j) (hε j) hf
    have h := hi.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (hnn j t x))] at h
    rw [hform]
    exact h.ne
  have hae : ∀ᵐ p ∂lam, 0 < p.1 ∧ FinitePot μ p.2 ∧
      (∀ V : ℝ, TendstoUniformlyOn (fun j a => g j p.2 a) (gl p.2) atTop (Set.Icc 0 V)) := by
    have h1 : ∀ᵐ p ∂lam, 0 < p.1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    have h2 : ∀ᵐ p ∂lam, FinitePot μ p.2 ∧
        (∀ V : ℝ, TendstoUniformlyOn (fun j a => g j p.2 a) (gl p.2) atTop (Set.Icc 0 V)) :=
      Measure.quasiMeasurePreserving_snd.ae (hfin.and hconv)
    filter_upwards [h1, h2] with p a b
    exact ⟨a, b⟩
  set qi : ℝ × E4 → ℝ := fun p => gl p.2 (L p.1 p.2) / B p.2 with hqi
  have hL0 : ∀ t x, FinitePot μ x → 0 ≤ L t x := fun t x hx =>
    ge_of_tendsto' (hlimL t x hx) fun _ => ENNReal.toReal_nonneg
  have hqlim : ∀ᵐ p ∂lam, Tendsto (fun i => q (φ i) p) atTop (𝓝 (qi p)) := by
    filter_upwards [hae] with p hp
    obtain ⟨_, hy, hu⟩ := hp
    have ha := hlimL p.1 p.2 hy
    have ha0 := hL0 p.1 p.2 hy
    have hunif : TendstoUniformlyOn (fun i a => g (φ i) p.2 a) (gl p.2) atTop
        (Set.Icc 0 (L p.1 p.2 + 1)) := fun s hs =>
      hφ.tendsto_atTop.eventually (hu (L p.1 p.2 + 1) s hs)
    have hin : Tendsto (fun i => (v (φ i) p.1 p.2).toReal) atTop
        (𝓝[Set.Icc 0 (L p.1 p.2 + 1)] (L p.1 p.2)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨ha, ?_⟩
      filter_upwards [ha.eventually_lt_const (lt_add_one _)] with i hi
      exact ⟨ENNReal.toReal_nonneg, hi.le⟩
    have hcont : ContinuousWithinAt (gl p.2) (Set.Icc 0 (L p.1 p.2 + 1)) (L p.1 p.2) :=
      (hgl.continuousOn p.2 _ ha0).mono Set.Icc_subset_Ici_self
    have h := (hunif.tendsto_comp hcont hin).div_const (B p.2)
    refine h.congr fun i => ?_
    simp only [hq, srcVal, ite_eq_right (hvfin (φ i) p.1 p.2 hy)]
    rw [ENNReal.toReal_ofReal ((hg _).nonneg _ _ ENNReal.toReal_nonneg)]
  have hqi0 : ∀ᵐ p ∂lam, 0 ≤ qi p := by
    filter_upwards [hqlim] with p hp
    exact ge_of_tendsto' hp fun i => div_nonneg ENNReal.toReal_nonneg (hB0 _).le
  set w : ℝ → E4 → ℝ≥0∞ := fun t x => ∫⁻ r in Set.Ioo 0 t, ∫⁻ y,
    ENNReal.ofReal (heatKernelBM 4 (t - r) x y) * srcVal gl y (ENNReal.ofReal (L r y)) ∂μ
    with hw
  have hwm : Measurable (Function.uncurry w) := by
    have h := heatLimit_measurable_step (Ω := Unit) (Kernel.const Unit μ) (fun _ => gl)
      (hgl.measurable.comp measurable_snd) 0 (fun _ r y => ENNReal.ofReal (L r y))
      (hLm.comp measurable_snd).ennreal_ofReal
    have h2 := h.comp (measurable_const.prodMk measurable_id :
      Measurable fun a : ℝ × E4 => ((() : Unit), a))
    have e : Function.uncurry w = fun a : ℝ × E4 => heatLimitStep (Kernel.const Unit μ)
        (fun _ => gl) 0 (fun _ r y => ENNReal.ofReal (L r y)) () a.1 a.2 := by
      funext a
      simp only [Function.uncurry, hw, heatLimitStep, sub_zero, Kernel.const_apply]
    rw [e]; exact h2
  have hwL : ∀ t x, FinitePot μ x → w t x = ENNReal.ofReal (L t x) := by
    intro t x hx
    have hf := heatLimit_test_integrable μ x hx k t
    have hdct : Tendsto (fun i => ∫ p, q (φ i) p * heatLimitTest k t 0 x p ∂lam) atTop
        (𝓝 (∫ p, qi p * heatLimitTest k t 0 x p ∂lam)) := by
      refine tendsto_integral_of_dominated_convergence (fun p => C0 * heatLimitTest k t 0 x p)
        (fun i => ((hqm _).mul (heatLimit_test_measurable _ _ _ _)).aestronglyMeasurable)
        (hf.const_mul C0) (fun i => Eventually.of_forall fun p => ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatLimit_test_nonneg k t 0 le_rfl x p)]
        exact mul_le_mul_of_nonneg_right (hqb _ _) (heatLimit_test_nonneg k t 0 le_rfl x p)
      · filter_upwards [hqlim] with p hp
        exact hp.mul_const _
    have hsame : Tendsto (fun i => ∫ p, q (φ i) p * heatLimitTest k t 0 x p ∂lam) atTop
        (𝓝 (L t x)) := by
      obtain ⟨l, hl⟩ := hcpt _ hf
      have hrest : Tendsto (fun i => (∫ p, q (φ i) p * heatLimitTest k t 0 x p ∂lam) -
          (v (φ i) t x).toReal) atTop (𝓝 0) := by
        have h0 : Tendsto (fun i => C0 * ∫ p,
            (heatLimitTest k t 0 x p - heatLimitTest k t (ε (φ i)) x p) ∂lam) atTop
            (𝓝 (C0 * ∫ _, (0 : ℝ) ∂lam)) := by
          refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence
            (heatLimitTest k t 0 x)
            (fun i => ((heatLimit_test_measurable _ _ _ _).sub
              (heatLimit_test_measurable _ _ _ _)).aestronglyMeasurable)
            hf (fun i => Eventually.of_forall fun p => ?_)
            (Eventually.of_forall fun p => ?_))
          · have h1 := hle (φ i) t x p
            have h2 := heatLimit_test_nonneg k t (ε (φ i)) (hε _) x p
            rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h1)]
            linarith
          · have hev : ∀ᶠ i in atTop,
                heatLimitTest k t (ε (φ i)) x p = heatLimitTest k t 0 x p := by
              by_cases h : p.1 < t
              · have : ∀ᶠ i in atTop, ε (φ i) < t - p.1 :=
                  (hε0.comp hφ.tendsto_atTop).eventually_lt_const (by linarith)
                filter_upwards [this] with i hi
                have h1 : p.1 < t - ε (φ i) := by linarith
                unfold heatLimitTest
                rw [sub_zero, Set.indicator_of_mem (show p.1 ∈ Set.Iio (t - ε (φ i)) from h1),
                  Set.indicator_of_mem (show p.1 ∈ Set.Iio t from h)]
              · refine Eventually.of_forall fun i => ?_
                have h1 : ¬p.1 < t - ε (φ i) := by have := hε (φ i); intro; linarith
                unfold heatLimitTest
                rw [sub_zero,
                  Set.indicator_of_notMem (show p.1 ∉ Set.Iio (t - ε (φ i)) from h1),
                  Set.indicator_of_notMem (show p.1 ∉ Set.Iio t from h)]
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [hev] with i hi
            rw [hi, sub_self]
        rw [integral_zero, mul_zero] at h0
        refine squeeze_zero_norm (fun i => ?_) h0
        have hi1 := hqint (φ i) t x 0 le_rfl hf
        have hi2 := hqint (φ i) t x (ε (φ i)) (hε _) hf
        have hf' : Integrable (heatLimitTest k t (ε (φ i)) x) lam :=
          hf.mono' (heatLimit_test_measurable _ _ _ _).aestronglyMeasurable
            (Eventually.of_forall fun p => by
              rw [Real.norm_eq_abs, abs_of_nonneg (heatLimit_test_nonneg _ _ _ (hε _) _ _)]
              exact hle _ _ _ _)
        rw [hreal, ← integral_sub hi1 hi2, ← integral_const_mul]
        refine norm_integral_le_of_norm_le ((hf.sub hf').const_mul C0)
          (Eventually.of_forall fun p => ?_)
        rw [← mul_sub, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (sub_nonneg.2 (hle (φ i) t x p))]
        exact mul_le_mul_of_nonneg_right (hqb _ _) (sub_nonneg.2 (hle _ _ _ _))
      have h := hrest.add (hlimL t x hx)
      rw [zero_add] at h
      exact h.congr fun i => by ring
    have heL : L t x = ∫ p, qi p * heatLimitTest k t 0 x p ∂lam :=
      tendsto_nhds_unique hsame hdct
    have hint : Integrable (fun p => qi p * heatLimitTest k t 0 x p) lam := by
      have hm : AEStronglyMeasurable qi lam :=
        aestronglyMeasurable_of_tendsto_ae atTop
          (fun i => (hqm (φ i)).aestronglyMeasurable) hqlim
      refine hf.bdd_mul (c := C0) hm ?_
      filter_upwards [hqlim] with p hp
      rw [Real.norm_eq_abs]
      exact le_of_tendsto' hp.abs fun i => hqb _ _
    have hpos : ∀ᵐ p ∂lam, 0 ≤ qi p * heatLimitTest k t 0 x p := by
      filter_upwards [hqi0] with p hp
      exact mul_nonneg hp (heatLimit_test_nonneg k t 0 le_rfl x p)
    rw [heL, ofReal_integral_eq_lintegral_ofReal hint hpos]
    have hm : AEMeasurable (fun p => ENNReal.ofReal (qi p * heatLimitTest k t 0 x p)) lam :=
      hint.aemeasurable.ennreal_ofReal
    rw [hlam] at hm ⊢
    rw [lintegral_prod _ hm, hw]
    simp only
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r => ?_
    by_cases h0 : 0 < r
    · by_cases h1 : r < t
      · rw [Set.indicator_of_mem (show r ∈ Set.Ioo 0 t from ⟨h0, h1⟩),
          Set.indicator_of_mem (show r ∈ Set.Ioi (0 : ℝ) from h0)]
        refine lintegral_congr_ae ?_
        filter_upwards [hfin] with y hy
        have hp : 0 ≤ heatKernelBM 4 (t - r) x y :=
          heatLimit_kernel_nonneg (by linarith) x y
        have e : qi (r, y) * heatLimitTest k t 0 x (r, y) =
            heatKernelBM 4 (t - r) x y * gl y (L r y) := by
          have hb : B y ≠ 0 := (hB0 y).ne'
          have h1' : r ∈ Set.Iio (t - 0) := by rw [sub_zero]; exact h1
          simp only [hqi, heatLimitTest, Set.indicator_of_mem h1']
          change _ / B y * (_ * B y) = _
          field_simp
        rw [e, ENNReal.ofReal_mul hp]
        simp only [srcVal, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (hL0 r y hy)]
      · rw [Set.indicator_of_notMem (fun h => h1 h.2),
          Set.indicator_of_mem (show r ∈ Set.Ioi (0 : ℝ) from h0)]
        simp [heatLimitTest, h1]
    · rw [Set.indicator_of_notMem (fun h => h0 h.1),
        Set.indicator_of_notMem (show r ∉ Set.Ioi (0 : ℝ) from h0)]
  refine ⟨φ, hφ, w, ⟨hwm, fun t x => ?_⟩, fun t x hx => ?_⟩
  · show (∫⁻ r in Set.Ioo 0 t, ∫⁻ y, ENNReal.ofReal (heatKernelBM 4 (t - r) x y) *
        srcVal gl y (ENNReal.ofReal (L r y)) ∂μ) = _
    refine lintegral_congr fun r => lintegral_congr_ae ?_
    filter_upwards [hfin] with y hy
    rw [hwL r y hy]
  · rw [hwL t x hx]
    refine ⟨ENNReal.ofReal_ne_top, fun j => hvfin j t x hx, ?_⟩
    rw [ENNReal.toReal_ofReal (hL0 t x hx)]
    exact hlimL t x hx

end D4
