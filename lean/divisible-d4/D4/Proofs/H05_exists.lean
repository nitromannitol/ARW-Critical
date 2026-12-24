/-
Existence for the equation with a measure as source: solve with the last `ε` of time
omitted, take a subsequence along which the source densities converge against `L^1`,
and identify the limit of the sources by continuity in the value variable.
-/
import D4.Pieces.Heat
import D4.Proofs.Shared.WeakSubseq

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

private lemma H05_hk_nonneg {t : ℝ} (ht : 0 ≤ t) (x y : E4) : 0 ≤ heatKernelBM 4 t x y := by
  unfold heatKernelBM
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)

/-- The heat kernel cut to the times before `t`. -/
private noncomputable def H05_kf (t : ℝ) (x : E4) (p : ℝ × E4) : ℝ :=
  if p.1 < t then heatKernelBM 4 (t - p.1) x p.2 else 0

private lemma H05_kf_nonneg (t : ℝ) (x : E4) (p : ℝ × E4) : 0 ≤ H05_kf t x p := by
  unfold H05_kf
  split_ifs with h
  · exact H05_hk_nonneg (by linarith) _ _
  · exact le_rfl

private lemma H05_kf_measurable :
    Measurable fun z : (ℝ × E4) × (ℝ × E4) => H05_kf z.1.1 z.1.2 z.2 := by
  unfold H05_kf heatKernelBM
  refine Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) ?_ measurable_const
  fun_prop

private lemma H05_kf_measurable' (t : ℝ) (x : E4) : Measurable (H05_kf t x) :=
  H05_kf_measurable.comp ((measurable_const (a := (t, x))).prodMk measurable_id)

private lemma H05_srcVal_measurable {g : E4 → ℝ → ℝ} (hg : IsSource g)
    {F : ℝ × E4 → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun p : ℝ × E4 => srcVal g p.2 (F p) := by
  unfold srcVal
  refine Measurable.ite (hF (measurableSet_singleton ∞)) measurable_const ?_
  exact ENNReal.measurable_ofReal.comp
    (hg.measurable.comp (measurable_snd.prodMk hF.ennreal_toReal))

/-- The time measure on `(0, ∞)` times `μ`. -/
private noncomputable abbrev H05_nu (μ : Measure E4) : Measure (ℝ × E4) :=
  (volume.restrict (Set.Ioi (0 : ℝ))).prod μ

private lemma H05_iterated (μ : Measure E4) [SFinite μ] (t : ℝ) (x : E4)
    {F : ℝ × E4 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, ENNReal.ofReal (H05_kf t x p) * F p ∂(H05_nu μ)
      = ∫⁻ r in Set.Ioo 0 t, ∫⁻ y,
          ENNReal.ofReal (heatKernelBM 4 (t - r) x y) * F (r, y) ∂μ := by
  have hm : Measurable fun p : ℝ × E4 => ENNReal.ofReal (H05_kf t x p) * F p :=
    ((H05_kf_measurable' t x).ennreal_ofReal).mul hF
  rw [lintegral_prod _ hm.aemeasurable]
  have h1 : ∀ r : ℝ, ∫⁻ y, ENNReal.ofReal (H05_kf t x (r, y)) * F (r, y) ∂μ
      = (Set.Iio t).indicator (fun r => ∫⁻ y,
          ENNReal.ofReal (heatKernelBM 4 (t - r) x y) * F (r, y) ∂μ) r := by
    intro r
    by_cases h : r < t
    · simp [H05_kf, h]
    · simp [H05_kf, h]
  simp_rw [h1]
  rw [setLIntegral_indicator measurableSet_Iio, Set.inter_comm, Set.Ioi_inter_Iio]

/-- The iterates of the equation with the last `ε` omitted. -/
private noncomputable def H05_w (μ : Measure E4) (g : E4 → ℝ → ℝ) (ε : ℝ) :
    ℕ → ℝ × E4 → ℝ≥0∞
  | 0 => fun _ => 0
  | n + 1 => fun z => ∫⁻ p, ENNReal.ofReal (H05_kf z.1 z.2 p) *
      (if p.1 < z.1 - ε then srcVal g p.2 (H05_w μ g ε n p) else 0) ∂(H05_nu μ)

private lemma H05_w_measurable (μ : Measure E4) [SFinite μ] {g : E4 → ℝ → ℝ}
    (hg : IsSource g) (ε : ℝ) : ∀ n, Measurable (H05_w μ g ε n)
  | 0 => measurable_const
  | n + 1 => by
    have ih := H05_w_measurable μ hg ε n
    refine Measurable.lintegral_prod_right'
      (f := fun q : (ℝ × E4) × (ℝ × E4) => ENNReal.ofReal (H05_kf q.1.1 q.1.2 q.2) *
        (if q.2.1 < q.1.1 - ε then srcVal g q.2.2 (H05_w μ g ε n q.2) else 0)) ?_
    refine H05_kf_measurable.ennreal_ofReal.mul ?_
    refine Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) ?_ measurable_const
    exact (H05_srcVal_measurable hg ih).comp measurable_snd

private lemma H05_w_stable (μ : Measure E4) [SFinite μ] (g : E4 → ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ (n : ℕ) (z : ℝ × E4), z.1 ≤ n * ε → H05_w μ g ε (n + 1) z = H05_w μ g ε n z := by
  intro n
  induction n with
  | zero =>
    intro z hz
    have hz' : z.1 ≤ 0 := by simpa using hz
    show (∫⁻ p, ENNReal.ofReal (H05_kf z.1 z.2 p) *
      (if p.1 < z.1 - ε then srcVal g p.2 (H05_w μ g ε 0 p) else 0) ∂(H05_nu μ)) = 0
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    have h0 : ∀ᵐ p ∂(H05_nu μ), 0 < p.1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [h0] with p hp
    have : ¬ p.1 < z.1 - ε := by intro h; linarith
    simp [this]
  | succ n ih =>
    intro z hz
    show (∫⁻ p, ENNReal.ofReal (H05_kf z.1 z.2 p) *
        (if p.1 < z.1 - ε then srcVal g p.2 (H05_w μ g ε (n + 1) p) else 0) ∂(H05_nu μ))
      = ∫⁻ p, ENNReal.ofReal (H05_kf z.1 z.2 p) *
        (if p.1 < z.1 - ε then srcVal g p.2 (H05_w μ g ε n p) else 0) ∂(H05_nu μ)
    refine lintegral_congr fun p => ?_
    split_ifs with h
    · rw [ih p (by push_cast at hz; linarith)]
    · rfl

private lemma H05_w_stable_le (μ : Measure E4) [SFinite μ] (g : E4 → ℝ → ℝ) {ε : ℝ} (hε : 0 < ε)
    (n m : ℕ) (hnm : n ≤ m) (z : ℝ × E4) (hz : z.1 ≤ n * ε) :
    H05_w μ g ε m z = H05_w μ g ε n z := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    rw [H05_w_stable μ g hε m z (hz.trans (by gcongr)), ih]

/-- The solution with the last `ε` omitted. -/
private lemma H05_approx (μ : Measure E4) [SFinite μ] {g : E4 → ℝ → ℝ} (hg : IsSource g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℝ × E4 → ℝ≥0∞, Measurable u ∧ ∀ z : ℝ × E4,
      u z = ∫⁻ p, ENNReal.ofReal (H05_kf z.1 z.2 p) *
        (if p.1 < z.1 - ε then srcVal g p.2 (u p) else 0) ∂(H05_nu μ) := by
  have hceil : ∀ t : ℝ, t ≤ (⌈t / ε⌉₊ : ℝ) * ε := by
    intro t
    exact (div_le_iff₀ hε).mp (Nat.le_ceil _)
  refine ⟨fun z => H05_w μ g ε ⌈z.1 / ε⌉₊ z, ?_, fun z => ?_⟩
  · refine measurable_from_prod_countable_right (fun n => ?_) |>.comp
      (f := fun z : ℝ × E4 => (⌈z.1 / ε⌉₊, z)) (g := fun q : ℕ × (ℝ × E4) => H05_w μ g ε q.1 q.2)
      (by fun_prop)
    exact H05_w_measurable μ hg ε n
  · dsimp only
    rw [← H05_w_stable μ g hε _ z (hceil z.1)]
    show (∫⁻ p, ENNReal.ofReal (H05_kf z.1 z.2 p) *
        (if p.1 < z.1 - ε then srcVal g p.2 (H05_w μ g ε ⌈z.1 / ε⌉₊ p) else 0) ∂(H05_nu μ)) = _
    refine lintegral_congr fun p => ?_
    split_ifs with h
    · have hle : ⌈p.1 / ε⌉₊ ≤ ⌈z.1 / ε⌉₊ :=
        Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hε.le)
      rw [H05_w_stable_le μ g hε _ _ hle p (hceil p.1)]
    · rfl

/-- The potential of a polynomial weight is finite at a point of finite potentials. -/
private lemma H05_weight (μ : Measure E4) [SFinite μ] {x : E4} (hx : FinitePot μ x)
    (C : ℝ) (hC : 0 ≤ C) (k : ℕ) (t : ℝ) :
    ∫⁻ p, ENNReal.ofReal (H05_kf t x p) * ENNReal.ofReal (C * (1 + ‖p.2‖) ^ k) ∂(H05_nu μ)
      < ∞ := by
  have hFm : Measurable fun p : ℝ × E4 => ENNReal.ofReal (C * (1 + ‖p.2‖) ^ k) := by fun_prop
  rw [H05_iterated μ t x hFm]
  rcases le_or_gt t 0 with ht | ht
  · rw [Set.Ioo_eq_empty (not_lt.mpr ht)]
    simp
  -- reverse the time
  set Φ : ℝ → ℝ≥0∞ := fun s => ∫⁻ y, ENNReal.ofReal (heatKernelBM 4 s x y) *
    ENNReal.ofReal (C * (1 + ‖y‖) ^ k) ∂μ with hΦ
  have hrev : ∫⁻ r in Set.Ioo 0 t, Φ (t - r) = ∫⁻ s in Set.Ioo 0 t, Φ s := by
    have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ)
        t).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.subLeft t).measurableEmbedding Φ (Set.Ioo 0 t)
    have hpre : (fun r => t - r) ⁻¹' Set.Ioo 0 t = Set.Ioo 0 t := by
      ext r
      simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> intro hr <;> constructor <;> linarith [hr.1, hr.2]
    rwa [hpre] at h
  change ∫⁻ r in Set.Ioo 0 t, Φ (t - r) < ∞
  rw [hrev]
  have hbound : ∫⁻ s in Set.Ioo 0 t, Φ s ≤ ENNReal.ofReal (C * 2 ^ k) *
      ∫⁻ s in Set.Ioo 0 t, ∫⁻ y,
        ENNReal.ofReal (heatKernelBM 4 s x y * (1 + ‖y‖ ^ 2) ^ k) ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
    rw [hΦ]
    dsimp only
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    have hk0 := H05_hk_nonneg hs.1.le x y
    rw [← ENNReal.ofReal_mul hk0, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : (1 + ‖y‖) ^ k ≤ 2 ^ k * (1 + ‖y‖ ^ 2) ^ k := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ k
      nlinarith [sq_nonneg (‖y‖ - 1), norm_nonneg y]
    calc heatKernelBM 4 s x y * (C * (1 + ‖y‖) ^ k)
        ≤ heatKernelBM 4 s x y * (C * (2 ^ k * (1 + ‖y‖ ^ 2) ^ k)) := by gcongr
      _ = C * 2 ^ k * (heatKernelBM 4 s x y * (1 + ‖y‖ ^ 2) ^ k) := by ring
  exact hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hx t ht k))

/-- H05.  Existence. -/
theorem H05_exists_holds (h1 : H01_finitePoints) : H05_exists := by
  intro μ hμ g hg
  have : IsLocallyFiniteMeasure μ := hμ.1
  have hae : ∀ᵐ x ∂μ, FinitePot μ x := (h1 μ hμ).2
  obtain ⟨C0, k0, hC0⟩ := hg.growth
  set C : ℝ := |C0| + 1 with hCdef
  have hCpos : 0 < C := by positivity
  set W : E4 → ℝ := fun y => C * (1 + ‖y‖) ^ k0 with hW
  have hWpos : ∀ y, 0 < W y := fun y => by simp only [hW]; positivity
  have hgW : ∀ y v, 0 ≤ v → g y v ≤ W y := by
    intro y v hv
    refine (hC0 y v hv).trans ?_
    simp only [hW]
    gcongr
    rw [hCdef]
    linarith [le_abs_self C0]
  have hsrc : ∀ y (a : ℝ≥0∞), srcVal g y a ≤ ENNReal.ofReal (W y) := by
    intro y a
    unfold srcVal
    split_ifs
    · exact zero_le
    · exact ENNReal.ofReal_le_ofReal (hgW y _ ENNReal.toReal_nonneg)
  have hsrc_top : ∀ y (a : ℝ≥0∞), srcVal g y a ≠ ∞ := fun y a =>
    ((hsrc y a).trans_lt ENNReal.ofReal_lt_top).ne
  -- the approximate solutions
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hεdef
  have hεpos : ∀ n, 0 < ε n := fun n => by simp only [hεdef]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose u hum hu using fun n => H05_approx μ hg (hεpos n)
  -- their source densities
  set q : ℕ → ℝ × E4 → ℝ := fun n p => (srcVal g p.2 (u n p)).toReal / W p.2 with hq
  have hqm : ∀ n, Measurable (q n) := by
    intro n
    refine (H05_srcVal_measurable hg (hum n)).ennreal_toReal.div ?_
    simp only [hW]
    fun_prop
  have hq0 : ∀ n p, 0 ≤ q n p := fun n p => div_nonneg ENNReal.toReal_nonneg (hWpos _).le
  have hq1 : ∀ n p, q n p ≤ 1 := by
    intro n p
    refine (div_le_one (hWpos _)).mpr ?_
    exact ENNReal.toReal_le_of_le_ofReal (hWpos _).le (hsrc _ _)
  obtain ⟨κ, hκ, hconv⟩ := exists_subseq_tendsto_integral_mul_one (H05_nu μ) q
    (fun n => (hqm n).aestronglyMeasurable)
    (fun n p => abs_le.mpr ⟨by linarith [hq0 n p], hq1 n p⟩)
  -- the limit
  set V : ℝ × E4 → ℝ := fun z => liminf (fun j => (u (κ j) z).toReal) atTop with hV
  have hVm : Measurable V := Measurable.liminf fun j => (hum (κ j)).ennreal_toReal
  set v : ℝ → E4 → ℝ≥0∞ := fun t x => ∫⁻ p, ENNReal.ofReal (H05_kf t x p) *
    srcVal g p.2 (ENNReal.ofReal (V p)) ∂(H05_nu μ) with hv
  have hSm : Measurable fun p : ℝ × E4 => srcVal g p.2 (ENNReal.ofReal (V p)) :=
    H05_srcVal_measurable hg hVm.ennreal_ofReal
  have hvm : Measurable (Function.uncurry v) := by
    refine Measurable.lintegral_prod_right'
      (f := fun w : (ℝ × E4) × (ℝ × E4) => ENNReal.ofReal (H05_kf w.1.1 w.1.2 w.2) *
        srcVal g w.2.2 (ENNReal.ofReal (V w.2))) ?_
    exact H05_kf_measurable.ennreal_ofReal.mul (hSm.comp measurable_snd)
  -- bounds at a point of finite potentials
  have hule : ∀ n t x, u n (t, x) ≤ ∫⁻ p, ENNReal.ofReal (H05_kf t x p) *
      ENNReal.ofReal (W p.2) ∂(H05_nu μ) := by
    intro n t x
    rw [hu n (t, x)]
    refine lintegral_mono fun p => mul_le_mul_right ?_ _
    split_ifs
    exacts [hsrc _ _, zero_le]
  set f : ℝ → E4 → ℝ × E4 → ℝ := fun t x p => H05_kf t x p * W p.2 with hf
  have hfm : ∀ t x, Measurable (f t x) := by
    intro t x
    refine (H05_kf_measurable' t x).mul ?_
    simp only [hW]
    fun_prop
  have hf0 : ∀ t x p, 0 ≤ f t x p := fun t x p =>
    mul_nonneg (H05_kf_nonneg _ _ _) (hWpos _).le
  have hstep : ∀ t x, FinitePot μ x → Integrable (f t x) (H05_nu μ) ∧ ∃ L : ℝ,
      Tendsto (fun j => (u (κ j) (t, x)).toReal) atTop (𝓝 L) ∧
      Tendsto (fun j => ∫ p, q (κ j) p * f t x p ∂(H05_nu μ)) atTop (𝓝 L) := by
    intro t x hx
    have hfin := H05_weight μ hx C hCpos.le k0 t
    change ∫⁻ p, ENNReal.ofReal (H05_kf t x p) * ENNReal.ofReal (W p.2) ∂(H05_nu μ) < ∞ at hfin
    have hfint : Integrable (f t x) (H05_nu μ) := by
      refine ⟨(hfm t x).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (hf0 t x))]
      refine lt_of_eq_of_lt (lintegral_congr fun p => ?_) hfin
      rw [hf]
      exact ENNReal.ofReal_mul (H05_kf_nonneg _ _ _)
    -- the approximate solution as an integral
    set χ : ℕ → ℝ × E4 → ℝ := fun n p => if p.1 < t - ε n then 1 else 0 with hχ
    have hχm : ∀ n, Measurable (χ n) := fun n =>
      Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_const
        measurable_const
    have hχ0 : ∀ n p, 0 ≤ χ n p := fun n p => by
      simp only [hχ]; split_ifs <;> norm_num
    have hχ1 : ∀ n p, χ n p ≤ 1 := fun n p => by
      simp only [hχ]; split_ifs <;> norm_num
    have hrepr : ∀ n, (u n (t, x)).toReal = ∫ p, q n p * f t x p * χ n p ∂(H05_nu μ) := by
      intro n
      have h0 : ∀ p, 0 ≤ q n p * f t x p * χ n p := fun p =>
        mul_nonneg (mul_nonneg (hq0 _ _) (hf0 t x _)) (hχ0 _ _)
      have hm : Measurable fun p => q n p * f t x p * χ n p := ((hqm n).mul (hfm t x)).mul (hχm n)
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hm.aestronglyMeasurable,
        hu n (t, x)]
      congr 1
      refine lintegral_congr fun p => ?_
      dsimp only
      by_cases h : p.1 < t - ε n
      · have hqW : q n p * W p.2 = (srcVal g p.2 (u n p)).toReal := by
          simp only [hq]
          exact div_mul_cancel₀ _ (hWpos _).ne'
        have : q n p * f t x p * χ n p = H05_kf t x p * (srcVal g p.2 (u n p)).toReal := by
          simp only [hχ, ite_eq_left h, mul_one, hf]
          rw [← hqW]; ring
        rw [this, ENNReal.ofReal_mul (H05_kf_nonneg _ _ _),
          ENNReal.ofReal_toReal (hsrc_top _ _), ite_eq_left h]
      · simp [hχ, h]
    -- the omitted part is small
    have hsmall : Tendsto (fun j => ∫ p, q (κ j) p * f t x p * (1 - χ (κ j) p) ∂(H05_nu μ))
        atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _ : ℝ × E4, (0 : ℝ) ∂(H05_nu μ) by simp]
      refine tendsto_integral_of_dominated_convergence (f t x) (fun j => ?_) hfint (fun j => ?_) ?_
      · exact (((hqm _).mul (hfm t x)).mul (measurable_const.sub (hχm _))).aestronglyMeasurable
      · refine Eventually.of_forall fun p => ?_
        have h1 : 0 ≤ 1 - χ (κ j) p := by linarith [hχ1 (κ j) p]
        rw [Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (mul_nonneg (hq0 _ _) (hf0 t x _)) h1)]
        calc q (κ j) p * f t x p * (1 - χ (κ j) p) ≤ 1 * f t x p * 1 := by
              have h2 : 1 - χ (κ j) p ≤ 1 := by linarith [hχ0 (κ j) p]
              gcongr
              · exact mul_nonneg zero_le_one (hf0 t x _)
              · exact hf0 t x _
              · exact hq1 _ _
          _ = f t x p := by ring
      · refine Eventually.of_forall fun p => ?_
        rcases lt_or_ge p.1 t with h | h
        · have hev : ∀ᶠ j in atTop, χ (κ j) p = 1 := by
            have := (hεlim.comp hκ.tendsto_atTop).eventually (gt_mem_nhds (sub_pos.mpr h))
            filter_upwards [this] with j hj
            have hj' : ε (κ j) < t - p.1 := hj
            have : p.1 < t - ε (κ j) := by linarith
            simp only [hχ, ite_eq_left this]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev] with j hj
          simp [hj]
        · have : f t x p = 0 := by
            simp [hf, H05_kf, not_lt.mpr h]
          simp [this]
    obtain ⟨L, hL⟩ := hconv (f t x) hfint
    have hlim : Tendsto (fun j => (u (κ j) (t, x)).toReal) atTop (𝓝 L) := by
      have h := hL.sub hsmall
      rw [sub_zero] at h
      refine h.congr fun j => ?_
      have hi1 : Integrable (fun p => q (κ j) p * f t x p) (H05_nu μ) := by
        refine hfint.bdd_mul (c := 1) (hqm _).aestronglyMeasurable
          (Eventually.of_forall fun p => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hq0 _ _)]
        exact hq1 _ _
      have hi2 : Integrable (fun p => q (κ j) p * f t x p * (1 - χ (κ j) p)) (H05_nu μ) := by
        refine hi1.mul_bdd (c := 1)
          (measurable_const.sub (hχm _)).aestronglyMeasurable
          (Eventually.of_forall fun p => ?_)
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hχ1 (κ j) p], by linarith [hχ0 (κ j) p]⟩
      rw [hrepr, ← integral_sub hi1 hi2]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      ring
    exact ⟨hfint, L, hlim, hL⟩
  have hmain : ∀ t x, FinitePot μ x → v t x = ENNReal.ofReal (V (t, x)) := by
    intro t x hx
    obtain ⟨hfint, L, hlim, hL⟩ := hstep t x hx
    have hVL : V (t, x) = L := by
      simp only [hV]
      exact hlim.liminf_eq
    -- identify the limit of the sources
    have hptw : ∀ᵐ p ∂(H05_nu μ),
        Tendsto (fun j => q (κ j) p) atTop (𝓝 (g p.2 (max (V p) 0) / W p.2)) := by
      have h2 : ∀ᵐ p ∂(H05_nu μ), FinitePot μ p.2 :=
        Measure.quasiMeasurePreserving_snd.ae hae
      filter_upwards [h2] with p hp
      have hfinp := H05_weight μ hp C hCpos.le k0 p.1
      change ∫⁻ z, ENNReal.ofReal (H05_kf p.1 p.2 z) * ENNReal.ofReal (W z.2) ∂(H05_nu μ)
        < ∞ at hfinp
      have htop : ∀ j, u (κ j) p ≠ ∞ := fun j => ((hule (κ j) p.1 p.2).trans_lt hfinp).ne
      -- convergence of the values at `p`
      obtain ⟨_, l, hl, _⟩ := hstep p.1 p.2 hp
      have hVp : V p = l := by
        simp only [hV]
        exact hl.liminf_eq
      have hl0 : 0 ≤ l := ge_of_tendsto' hl fun j => ENNReal.toReal_nonneg
      rw [hVp, max_eq_left hl0]
      have hw : Tendsto (fun j => g p.2 (u (κ j) p).toReal) atTop (𝓝 (g p.2 l)) := by
        refine (hg.continuousOn p.2 l hl0).tendsto.comp ?_
        exact tendsto_nhdsWithin_iff.mpr
          ⟨hl, Eventually.of_forall fun j => ENNReal.toReal_nonneg⟩
      refine (hw.div_const (W p.2)).congr fun j => ?_
      simp only [hq, srcVal, ite_eq_right (htop j)]
      rw [ENNReal.toReal_ofReal (hg.nonneg _ _ ENNReal.toReal_nonneg)]
    have hL2 : Tendsto (fun j => ∫ p, q (κ j) p * f t x p ∂(H05_nu μ)) atTop
        (𝓝 (∫ p, g p.2 (max (V p) 0) / W p.2 * f t x p ∂(H05_nu μ))) := by
      refine tendsto_integral_of_dominated_convergence (f t x)
        (fun j => ((hqm _).mul (hfm t x)).aestronglyMeasurable) hfint (fun j => ?_) ?_
      · refine Eventually.of_forall fun p => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hq0 _ _) (hf0 t x _))]
        exact mul_le_of_le_one_left (hf0 t x _) (hq1 _ _)
      · filter_upwards [hptw] with p hp
        exact hp.mul_const _
    have hLeq := tendsto_nhds_unique hL hL2
    -- conclude
    have hnn : ∀ p : ℝ × E4, 0 ≤ g p.2 (max (V p) 0) / W p.2 * f t x p := fun p =>
      mul_nonneg (div_nonneg (hg.nonneg _ _ (le_max_right _ _)) (hWpos _).le) (hf0 t x _)
    have hmg : Measurable fun p : ℝ × E4 => g p.2 (max (V p) 0) / W p.2 * f t x p := by
      refine (Measurable.div ?_ ?_).mul (hfm t x)
      · exact hg.measurable.comp (measurable_snd.prodMk (hVm.max measurable_const))
      · simp only [hW]
        fun_prop
    rw [hVL, hLeq,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hmg.aestronglyMeasurable,
      ENNReal.ofReal_toReal]
    · simp only [hv]
      refine lintegral_congr fun p => ?_
      have hS : srcVal g p.2 (ENNReal.ofReal (V p)) = ENNReal.ofReal (g p.2 (max (V p) 0)) := by
        rw [srcVal, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal']
      have : g p.2 (max (V p) 0) / W p.2 * f t x p = H05_kf t x p * g p.2 (max (V p) 0) := by
        simp only [hf]
        have := (hWpos p.2).ne'
        field_simp
      rw [this, hS, ENNReal.ofReal_mul (H05_kf_nonneg _ _ _)]
    · refine ((lintegral_mono fun p => ?_).trans_lt (hfint.lintegral_lt_top)).ne
      refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (hf0 t x _) ?_)
      exact (div_le_one (hWpos _)).mpr (hgW _ _ (le_max_right _ _))
  refine ⟨v, hvm, fun t x => ?_⟩
  have hvae : ∀ᵐ p ∂(H05_nu μ), v p.1 p.2 = ENNReal.ofReal (V p) := by
    have h2 : ∀ᵐ p ∂(H05_nu μ), FinitePot μ p.2 :=
      Measure.quasiMeasurePreserving_snd.ae hae
    filter_upwards [h2] with p hp
    exact hmain p.1 p.2 hp
  have hSv : Measurable fun p : ℝ × E4 => srcVal g p.2 (v p.1 p.2) :=
    H05_srcVal_measurable hg hvm
  rw [← H05_iterated μ t x hSv]
  change (∫⁻ p, ENNReal.ofReal (H05_kf t x p) * srcVal g p.2 (ENNReal.ofReal (V p))
    ∂(H05_nu μ)) = _
  refine lintegral_congr_ae ?_
  filter_upwards [hvae] with p hp
  rw [hp]

end D4
