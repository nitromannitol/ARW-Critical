-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
import D4.Pieces.Evolution
import D4.Proofs.Shared.WalkKernel

/-! E04 (eq:B, l.1185-1222): the macroscopic ages. -/

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### The cutoff, the measure, the lattice and the test function -/

noncomputable def E04_cl (u : ℝ) : ℝ := max 0 (min 1 u)

lemma E04_cl_nonneg (u : ℝ) : 0 ≤ E04_cl u := le_max_left _ _

lemma E04_cl_le (u : ℝ) : E04_cl u ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma E04_cl_one {u : ℝ} (h : 1 ≤ u) : E04_cl u = 1 := by
  unfold E04_cl; rw [min_eq_left h, max_eq_right zero_le_one]

lemma E04_cl_zero {u : ℝ} (h : u ≤ 0) : E04_cl u = 0 := by
  unfold E04_cl; exact max_eq_left ((min_le_right _ _).trans h)

/-- The spatial cutoff at radius `R`. -/
noncomputable def E04_chi (R : ℝ) (y : E4) : ℝ := E04_cl (R + 1 - ‖y‖)

lemma E04_chi_cont (R : ℝ) : Continuous (E04_chi R) := by
  unfold E04_chi E04_cl; fun_prop

lemma E04_chi_one {R : ℝ} {y : E4} (h : ‖y‖ ≤ R) : E04_chi R y = 1 :=
  E04_cl_one (by linarith)

lemma E04_chi_zero {R : ℝ} {y : E4} (h : R + 1 ≤ ‖y‖) : E04_chi R y = 0 :=
  E04_cl_zero (by linarith)

lemma E04_chi_support (R : ℝ) : HasCompactSupport (E04_chi R) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E4) (R + 1))
    fun y hy => ?_
  rw [mem_closedBall_zero_iff]
  by_contra h
  exact hy (E04_chi_zero (not_le.1 h).le)

lemma E04_exp_integrable (μ : Measure E4) (hμ : GoodMeasure μ) (c : ℝ) (hc : 0 < c) :
    Integrable (fun y : E4 => Real.exp (-c * ‖y‖ ^ 2)) μ := by
  obtain ⟨-, ⟨C, k, hC⟩, -⟩ := hμ
  have hcont : Continuous fun y : E4 => Real.exp (-c * ‖y‖ ^ 2) := by fun_prop
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => (Real.exp_pos _).le)]
  have hpt : ∀ y : E4, ENNReal.ofReal (Real.exp (-c * ‖y‖ ^ 2))
      ≤ ∑' n : ℕ, (Metric.closedBall (0 : E4) ((n : ℝ) + 1)).indicator
          (fun _ => ENNReal.ofReal (Real.exp (-c * (n : ℝ)))) y := by
    intro y
    set n := ⌊‖y‖⌋₊ with hn
    have h1 : (n : ℝ) ≤ ‖y‖ := Nat.floor_le (norm_nonneg y)
    have h2 : ‖y‖ < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    refine le_trans ?_ (ENNReal.le_tsum n)
    rw [Set.indicator_of_mem (by rw [mem_closedBall_zero_iff]; exact h2.le)]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h3 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith
    have h4 : (n : ℝ) ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have := mul_le_mul_of_nonneg_left (h3.trans h4) hc.le
    linarith
  refine lt_of_le_of_lt (lintegral_mono hpt) ?_
  rw [lintegral_tsum fun n =>
    (measurable_const.indicator measurableSet_closedBall).aemeasurable]
  have hsum : Summable fun n : ℕ => |C| * ((n : ℝ) + 1) ^ k * Real.exp (-c * (n : ℝ)) := by
    have h0 := Real.summable_pow_mul_exp_neg_nat_mul k hc
    have h1 := (summable_nat_add_iff 1).2 h0
    refine (h1.mul_left (|C| * Real.exp c)).congr fun n => ?_
    have e : Real.exp (-c * (n : ℝ)) = Real.exp c * Real.exp (-c * ((n + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [e]; push_cast; ring
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => ?_)
    (hsum.tsum_ofReal_lt_top)
  rw [lintegral_indicator_const measurableSet_closedBall]
  have hR : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  refine (mul_le_mul_right ((hC _ hR).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

/-! ### The lattice -/

lemma E04_finite (ρ : ℝ) : {y : Z4 | ‖toE y‖ ≤ ρ}.Finite := by
  refine Set.Finite.subset (Fintype.piFinset fun _ : Fin 4 =>
    Finset.Icc (-⌈ρ⌉) ⌈ρ⌉).finite_toSet fun y hy => ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro k
  have h1 := (E04_coord (toE y) k).trans hy
  have h2 : |(y k : ℝ)| ≤ ρ := h1
  have h3 := abs_le.1 (h2.trans (Int.le_ceil ρ))
  rw [Finset.mem_Icc]
  exact ⟨by exact_mod_cast h3.1, by exact_mod_cast h3.2⟩

lemma E04_mass {N : ℝ} (hN : 0 < N) (w : Z4 → ℝ) (hw : ∀ y, 0 ≤ w y) (ρ : ℝ)
    (F : Finset Z4) (hF : ∀ y ∈ F, ‖N⁻¹ • toE y‖ ≤ ρ) :
    (N ^ 2)⁻¹ * ∑ y ∈ F, w y ≤ omegaPair N w (E04_chi ρ) := by
  have hs : Summable fun y : Z4 => w y * E04_chi ρ (N⁻¹ • toE y) := by
    refine summable_of_ne_finset_zero (s := (E04_finite ((ρ + 1) * N)).toFinset) fun y hy => ?_
    rw [Set.Finite.mem_toFinset] at hy
    have h1 : (ρ + 1) * N < ‖toE y‖ := not_le.1 hy
    rw [E04_chi_zero (by rw [E04_norm_smul hN, le_div_iff₀ hN]; exact h1.le), mul_zero]
  unfold omegaPair
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun y hy => ?_))
    (hs.sum_le_tsum F fun y _ => mul_nonneg (hw y) (E04_cl_nonneg _))
  rw [E04_chi_one (hF y hy), mul_one]

lemma E04_card (F : Finset ℕ) (u L : ℝ) (hL : 0 ≤ L)
    (h : ∀ m ∈ F, u < (m : ℝ) ∧ (m : ℝ) ≤ u + L) : (F.card : ℝ) ≤ L + 1 := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp; linarith
  have hsub : F ⊆ Finset.Icc (F.min' hne) (F.max' hne) := fun m hm =>
    Finset.mem_Icc.2 ⟨F.min'_le m hm, F.le_max' m hm⟩
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h1
  have h2 : F.min' hne ≤ F.max' hne := F.min'_le _ (F.max'_mem hne)
  have h3 : (F.card : ℝ) + (F.min' hne : ℝ) ≤ (F.max' hne : ℝ) + 1 := by
    have : F.card + F.min' hne ≤ F.max' hne + 1 := by omega
    exact_mod_cast this
  have h4 := (h _ (F.min'_mem hne)).1
  have h5 := (h _ (F.max'_mem hne)).2
  linarith

/-! ### The test function -/

noncomputable def E04_eta (T s : ℝ) : ℝ := E04_cl (1 + s) * E04_cl (T + 1 - s)

noncomputable def E04_psi (T δ h R t : ℝ) (z : E4) (q : ℝ × E4) : ℝ :=
  E04_eta T q.1 * E04_cl ((t - δ - q.1) / h) * E04_kf (max (t - q.1) δ) z q.2 * E04_chi R q.2

lemma E04_psi_cont {δ : ℝ} (hδ : 0 < δ) (T h R : ℝ) :
    Continuous fun p : (ℝ × E4) × (ℝ × E4) => E04_psi T δ h R p.1.1 p.1.2 p.2 := by
  have hpos : ∀ p : (ℝ × E4) × (ℝ × E4), 0 < max (p.1.1 - p.2.1) δ := fun p =>
    hδ.trans_le (le_max_right _ _)
  have hm : Continuous fun p : (ℝ × E4) × (ℝ × E4) => max (p.1.1 - p.2.1) δ := by fun_prop
  have hk : Continuous fun p : (ℝ × E4) × (ℝ × E4) =>
      E04_kf (max (p.1.1 - p.2.1) δ) p.1.2 p.2.2 := by
    unfold E04_kf
    refine Continuous.mul ?_ (Real.continuous_exp.comp ?_)
    · refine continuous_const.div (continuous_const.mul (hm.pow 2)) fun p => ?_
      have := hpos p
      have := Real.pi_pos
      positivity
    · refine Continuous.div ?_ hm fun p => (hpos p).ne'
      fun_prop
  have h1 : Continuous fun p : (ℝ × E4) × (ℝ × E4) => E04_eta T p.2.1 := by
    unfold E04_eta E04_cl; fun_prop
  have h2 : Continuous fun p : (ℝ × E4) × (ℝ × E4) => E04_cl ((p.1.1 - δ - p.2.1) / h) := by
    unfold E04_cl; fun_prop
  have h3 : Continuous fun p : (ℝ × E4) × (ℝ × E4) => E04_chi R p.2.2 :=
    (E04_chi_cont R).comp (continuous_snd.comp continuous_snd)
  exact ((h1.mul h2).mul hk).mul h3

lemma E04_psi_out {T δ h R t : ℝ} {z : E4} {q : ℝ × E4}
    (hq : q ∉ Set.Icc (-1 : ℝ) (T + 1) ×ˢ Metric.closedBall (0 : E4) (R + 1)) :
    E04_psi T δ h R t z q = 0 := by
  unfold E04_psi
  rw [Set.mem_prod, not_and_or] at hq
  rcases hq with hq | hq
  · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hq
    have : E04_eta T q.1 = 0 := by
      unfold E04_eta
      rcases hq with hq | hq
      · rw [E04_cl_zero (u := 1 + q.1) (by linarith), zero_mul]
      · rw [E04_cl_zero (u := T + 1 - q.1) (by linarith), mul_zero]
    rw [this, zero_mul, zero_mul, zero_mul]
  · rw [mem_closedBall_zero_iff, not_le] at hq
    rw [E04_chi_zero hq.le, mul_zero]

lemma E04_eta_one {T s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ T) : E04_eta T s = 1 := by
  unfold E04_eta
  rw [E04_cl_one (by linarith), E04_cl_one (by linarith), mul_one]

/-! ### The continuum function -/

noncomputable def E04_A (δ : ℝ) : ℝ := 4 / (Real.pi ^ 2 * δ ^ 2)

/-- The times `[0, T]`, all of space. -/
def E04_W (T : ℝ) : Set (ℝ × E4) := Set.Icc 0 T ×ˢ Set.univ

noncomputable def E04_nu (T : ℝ) (μ : Measure E4) : Measure (ℝ × E4) :=
  (volume.restrict (Set.Icc (0 : ℝ) T)).prod μ

/-- The integrand of `Bcont`. -/
noncomputable def E04_g (δ t : ℝ) (z : E4) (q : ℝ × E4) : ℝ :=
  if q.1 ≤ t - δ then E04_kf (max (t - q.1) δ) z q.2 else 0

/-- The Gaussian majorant. -/
noncomputable def E04_Bd (δ T' a : ℝ) (y : E4) : ℝ :=
  E04_A δ * Real.exp (2 * a ^ 2 / T') * Real.exp (-(1 / T') * ‖y‖ ^ 2)

lemma E04_A_pos {δ : ℝ} (hδ : 0 < δ) : 0 < E04_A δ := by
  have := Real.pi_pos
  unfold E04_A; positivity

lemma E04_W_meas (T : ℝ) : MeasurableSet (E04_W T) :=
  measurableSet_Icc.prod MeasurableSet.univ

lemma E04_timeSpace (μ : Measure E4) [IsLocallyFiniteMeasure μ] (T : ℝ) :
    (timeSpace μ).restrict (E04_W T) = E04_nu T μ := by
  rw [timeSpace, E04_W, E04_nu, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.2 Set.Icc_subset_Ici_self]

lemma E04_ae_time (T : ℝ) (μ : Measure E4) [IsLocallyFiniteMeasure μ] (m : Measure (ℝ × E4))
    (hm : m ≤ E04_nu T μ) : ∀ᵐ q ∂m, q.1 ∈ Set.Icc 0 T := by
  have h : ∀ᵐ q ∂(E04_nu T μ), q.1 ∈ Set.Icc 0 T := by
    unfold E04_nu
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  exact h.filter_mono (ae_mono hm)

lemma E04_Bd_nonneg {δ : ℝ} (hδ : 0 < δ) (T' a : ℝ) (y : E4) : 0 ≤ E04_Bd δ T' a y := by
  have := E04_A_pos hδ
  unfold E04_Bd; positivity

lemma E04_Bd_int (μ : Measure E4) (hμ : GoodMeasure μ) (δ a : ℝ) {T' : ℝ} (hT' : 0 < T') :
    Integrable (E04_Bd δ T' a) μ :=
  (E04_exp_integrable μ hμ (1 / T') (by positivity)).const_mul _

lemma E04_g_nonneg (δ t : ℝ) (z : E4) (q : ℝ × E4) : 0 ≤ E04_g δ t z q := by
  unfold E04_g; split
  · exact E04_kf_nonneg _ _ _
  · exact le_rfl

lemma E04_g_meas (δ t : ℝ) (z : E4) : Measurable (E04_g δ t z) := by
  have hm : Measurable fun q : ℝ × E4 => E04_kf (max (t - q.1) δ) z q.2 := by
    unfold E04_kf; fun_prop
  exact Measurable.ite (measurableSet_le measurable_fst measurable_const) hm measurable_const

lemma E04_g_le {δ T T' a t : ℝ} {z : E4} (hδ : 0 < δ) (hTT' : T ≤ T') (hδT' : δ ≤ T')
    (ht : t ≤ T) (hz : ‖z‖ ≤ a) (q : ℝ × E4) (hq : 0 ≤ q.1) :
    E04_g δ t z q ≤ E04_Bd δ T' a q.2 := by
  unfold E04_g; split
  · refine E04_kf_gauss hδ (le_max_right _ _) (max_le ?_ hδT') z q.2 hz
    linarith
  · exact E04_Bd_nonneg hδ _ _ _

lemma E04_g_int {δ T t : ℝ} (z : E4) (hδ : 0 < δ) (ht : t ≤ T) (μ : Measure E4)
    (hμ : GoodMeasure μ) (m : Measure (ℝ × E4)) (hm : m ≤ E04_nu T μ) :
    Integrable (E04_g δ t z) m := by
  have : IsLocallyFiniteMeasure μ := hμ.1
  have hT' : 0 < max T δ := hδ.trans_le (le_max_right _ _)
  have h : Integrable (fun q : ℝ × E4 => E04_Bd δ (max T δ) ‖z‖ q.2) (E04_nu T μ) :=
    (E04_Bd_int μ hμ δ ‖z‖ hT').comp_snd _
  refine Integrable.mono' (h.mono_measure hm) (E04_g_meas δ t z).aestronglyMeasurable ?_
  filter_upwards [E04_ae_time T μ m hm] with q hq
  rw [Real.norm_eq_abs, abs_of_nonneg (E04_g_nonneg _ _ _ _)]
  exact E04_g_le hδ (le_max_left _ _) (le_max_right _ _) ht le_rfl q hq.1

lemma E04_Bcont_eq {δ T t : ℝ} (z : E4) (hδ : 0 < δ) (γ : Measure (ℝ × E4)) (ht : t ≤ T) :
    Bcont δ γ t z = ∫ q, E04_g δ t z q ∂(γ.restrict (E04_W T)) := by
  have hSm : MeasurableSet {q : ℝ × E4 | 0 ≤ q.1 ∧ q.1 ≤ t - δ} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  unfold Bcont
  rw [← integral_indicator hSm, ← integral_indicator (E04_W_meas T)]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  by_cases h1 : 0 ≤ q.1 ∧ q.1 ≤ t - δ
  · have h2 : q ∈ E04_W T := ⟨⟨h1.1, by linarith [h1.2]⟩, Set.mem_univ _⟩
    have h3 : δ ≤ t - q.1 := by linarith [h1.2]
    rw [Set.indicator_of_mem (show q ∈ {q : ℝ × E4 | 0 ≤ q.1 ∧ q.1 ≤ t - δ} from h1),
      Set.indicator_of_mem h2]
    unfold E04_g
    rw [ite_eq_left h1.2, max_eq_left h3, E04_kern (hδ.trans_le h3)]
  · rw [Set.indicator_of_notMem (show q ∉ {q : ℝ × E4 | 0 ≤ q.1 ∧ q.1 ≤ t - δ} from h1)]
    by_cases h2 : q ∈ E04_W T
    · rw [Set.indicator_of_mem h2]
      unfold E04_g
      rw [ite_eq_right fun h => h1 ⟨h2.1.1, h⟩]
    · rw [Set.indicator_of_notMem h2]

/-- A fixed time has no mass. -/
lemma E04_null_time (T c : ℝ) (μ : Measure E4) [SFinite μ] (m : Measure (ℝ × E4))
    (hm : m ≤ E04_nu T μ) : ∀ᵐ q ∂m, q.1 ≠ c := by
  have hnull : E04_nu T μ (({c} : Set ℝ) ×ˢ (Set.univ : Set E4)) = 0 := by
    have h0 : (volume.restrict (Set.Icc (0 : ℝ) T)) {c} = 0 :=
      nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton)
    unfold E04_nu
    rw [Measure.prod_prod, h0, zero_mul]
  have h1 : m (({c} : Set ℝ) ×ˢ (Set.univ : Set E4)) = 0 :=
    nonpos_iff_eq_zero.1 ((hm _).trans_eq hnull)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with q hq h
  exact hq ⟨h, Set.mem_univ _⟩

/-- The integrand is continuous in `(t, z)` away from the cut time. -/
lemma E04_g_contAt {δ : ℝ} (hδ : 0 < δ) (p0 : ℝ × E4) (q : ℝ × E4) (hq : q.1 ≠ p0.1 - δ) :
    ContinuousAt (fun p : ℝ × E4 => E04_g δ p.1 p.2 q) p0 := by
  rcases lt_or_gt_of_ne hq with h | h
  · have hmx : Continuous fun p : ℝ × E4 => max (p.1 - q.1) δ :=
      (continuous_fst.sub continuous_const).max continuous_const
    have hpos : 0 < max (p0.1 - q.1) δ := hδ.trans_le (le_max_right _ _)
    have hd : ContinuousAt (fun p : ℝ × E4 => ‖p.2 - q.2‖ ^ 2) p0 :=
      ((continuous_snd.sub continuous_const).norm.pow 2).continuousAt
    have h1 : ContinuousAt (fun p : ℝ × E4 =>
        4 / (Real.pi ^ 2 * max (p.1 - q.1) δ ^ 2)) p0 := by
      refine ContinuousAt.div continuousAt_const
        (continuousAt_const.mul (hmx.continuousAt.pow 2)) ?_
      exact mul_ne_zero (pow_ne_zero _ Real.pi_ne_zero) (pow_ne_zero _ hpos.ne')
    have h2 : ContinuousAt (fun p : ℝ × E4 =>
        -(2 * ‖p.2 - q.2‖ ^ 2) / max (p.1 - q.1) δ) p0 :=
      ContinuousAt.div (continuousAt_const.mul hd).neg hmx.continuousAt hpos.ne'
    have hc : ContinuousAt (fun p : ℝ × E4 => E04_kf (max (p.1 - q.1) δ) p.2 q.2) p0 :=
      h1.mul h2.rexp
    refine hc.congr ?_
    have : ∀ᶠ p : ℝ × E4 in 𝓝 p0, q.1 + δ < p.1 :=
      (continuous_fst.tendsto p0).eventually_const_lt (by linarith)
    filter_upwards [this] with p hp
    exact (ite_eq_left (show q.1 ≤ p.1 - δ by linarith)).symm
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    have : ∀ᶠ p : ℝ × E4 in 𝓝 p0, p.1 < q.1 + δ :=
      (continuous_fst.tendsto p0).eventually_lt_const (by linarith)
    filter_upwards [this] with p hp
    exact (ite_eq_right (show ¬q.1 ≤ p.1 - δ by linarith)).symm

lemma E04_cont {δ T : ℝ} (hδ : 0 < δ) (μ : Measure E4) (hμ : GoodMeasure μ)
    (m : Measure (ℝ × E4)) (hm : m ≤ E04_nu T μ) :
    ContinuousOn (fun p : ℝ × E4 => ∫ q, E04_g δ p.1 p.2 q ∂m) (Set.Icc 0 T ×ˢ Set.univ) := by
  have : IsLocallyFiniteMeasure μ := hμ.1
  have hT' : 0 < max T δ := hδ.trans_le (le_max_right _ _)
  intro p0 hp0
  have hB : Integrable (fun q : ℝ × E4 => E04_Bd δ (max T δ) (‖p0.2‖ + 1) q.2)
      ((volume.restrict (Set.Icc (0 : ℝ) T)).prod μ) :=
    (E04_Bd_int μ hμ δ (‖p0.2‖ + 1) hT').comp_snd (volume.restrict (Set.Icc (0 : ℝ) T))
  have hBm : Integrable (fun q : ℝ × E4 => E04_Bd δ (max T δ) (‖p0.2‖ + 1) q.2) m :=
    Integrable.mono_measure hB hm
  have hnear : ∀ᶠ p : ℝ × E4 in 𝓝 p0, ‖p.2‖ ≤ ‖p0.2‖ + 1 :=
    (continuous_snd.norm.tendsto p0).eventually_le_const (lt_add_one _)
  have hbound : ∀ᶠ p : ℝ × E4 in 𝓝[Set.Icc 0 T ×ˢ Set.univ] p0,
      ∀ᵐ q ∂m, ‖E04_g δ p.1 p.2 q‖ ≤ E04_Bd δ (max T δ) (‖p0.2‖ + 1) q.2 := by
    filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with p hp hpW
    filter_upwards [E04_ae_time T μ m hm] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg (E04_g_nonneg δ p.1 p.2 q)]
    exact E04_g_le hδ (le_max_left T δ) (le_max_right T δ) hpW.1.2 hp q hq.1
  have hcont : ∀ᵐ q ∂m, ContinuousWithinAt (fun p : ℝ × E4 => E04_g δ p.1 p.2 q)
      (Set.Icc 0 T ×ˢ Set.univ) p0 := by
    filter_upwards [E04_null_time T (p0.1 - δ) μ m hm] with q hq
    exact (E04_g_contAt hδ p0 q hq).continuousWithinAt
  have hmeas : ∀ᶠ p : ℝ × E4 in 𝓝[Set.Icc 0 T ×ˢ Set.univ] p0,
      AEStronglyMeasurable (fun q => E04_g δ p.1 p.2 q) m :=
    Eventually.of_forall fun p => (E04_g_meas δ p.1 p.2).aestronglyMeasurable
  exact continuousWithinAt_of_dominated
    (F := fun (p : ℝ × E4) (q : ℝ × E4) => E04_g δ p.1 p.2 q)
    (bound := fun q : ℝ × E4 => E04_Bd δ (max T δ) (‖p0.2‖ + 1) q.2) hmeas hbound hBm hcont

/-! ### The tail and the cut-off difference in the continuum -/

lemma E04_tail_exists (μ : Measure E4) (hμ : GoodMeasure μ) {δ T T' e : ℝ} (a : ℝ) (hδ : 0 < δ)
    (hT' : 0 < T') (he : 0 < e) :
    ∃ n0 : ℕ, T * ∫ y, {y : E4 | (n0 : ℝ) < ‖y‖}.indicator (E04_Bd δ T' a) y ∂μ ≤ e := by
  have hBdμ := E04_Bd_int μ hμ δ a hT'
  have h0 : Tendsto (fun n : ℕ => ∫ y, {y : E4 | (n : ℝ) < ‖y‖}.indicator (E04_Bd δ T' a) y ∂μ)
      atTop (𝓝 (∫ _ : E4, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (E04_Bd δ T' a) (fun n => ?_) hBdμ
      (fun n => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
    · exact (hBdμ.indicator
        (measurableSet_lt measurable_const measurable_norm)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg
        (Set.indicator_nonneg (fun _ _ => E04_Bd_nonneg hδ _ _ _) _)]
      exact Set.indicator_le_self' (fun _ _ => E04_Bd_nonneg hδ _ _ _) _
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ‖y‖] with n hn
      rw [Set.indicator_of_notMem]
      exact not_lt.2 hn
  rw [integral_zero] at h0
  have h1 := h0.const_mul T
  rw [mul_zero] at h1
  exact (h1.eventually_le_const he).exists

lemma E04_psi_compact {δ : ℝ} (hδ : 0 < δ) (T h R t : ℝ) (z : E4) :
    Continuous (E04_psi T δ h R t z) ∧ HasCompactSupport (E04_psi T δ h R t z) := by
  refine ⟨(E04_psi_cont hδ T h R).comp (Continuous.prodMk_right (t, z)), ?_⟩
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc.prod (isCompact_closedBall (0 : E4) (R + 1)) :
      IsCompact (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Metric.closedBall (0 : E4) (R + 1)))
    fun q hq => ?_
  by_contra h'
  exact hq (E04_psi_out h')

lemma E04_psi_int {δ : ℝ} (hδ : 0 < δ) (T h R t : ℝ) (z : E4) (γ : Measure (ℝ × E4))
    [IsLocallyFiniteMeasure γ] :
    Integrable (E04_psi T δ h R t z) (γ.restrict (E04_W T)) :=
  ((E04_psi_compact hδ T h R t z).1.integrable_of_hasCompactSupport
    (E04_psi_compact hδ T h R t z).2).mono_measure Measure.restrict_le_self

lemma E04_contDiff {δ T T' h R a e t : ℝ} {z : E4} {n0 : ℕ} (hδ : 0 < δ) (hT : 0 < T)
    (hh0 : 0 < h) (hTT' : T ≤ T') (hδT' : δ ≤ T') (μ : Measure E4) (hμ : GoodMeasure μ)
    (m : Measure (ℝ × E4)) (hm : m ≤ E04_nu T μ) (ht : t ∈ Set.Icc 0 T) (hz : ‖z‖ ≤ a)
    (hpsi : Integrable (E04_psi T δ h R t z) m) (hRn : (n0 : ℝ) ≤ R)
    (htail : T * ∫ y, {y : E4 | (n0 : ℝ) < ‖y‖}.indicator (E04_Bd δ T' a) y ∂μ ≤ e)
    (hstrip : E04_A δ * (h * (μ (Metric.closedBall (0 : E4) (R + 1))).toReal) ≤ e) :
    |(∫ q, E04_psi T δ h R t z q ∂m) - ∫ q, E04_g δ t z q ∂m| ≤ 2 * e := by
  have : IsLocallyFiniteMeasure μ := hμ.1
  have hT'0 : 0 < T' := hδ.trans_le hδT'
  have hAδ0 := E04_A_pos hδ
  have hBdμ := E04_Bd_int μ hμ δ a hT'0
  set I1 : ℝ × E4 → ℝ := fun q => {y : E4 | (n0 : ℝ) < ‖y‖}.indicator (E04_Bd δ T' a) q.2 with hI1
  set box : Set (ℝ × E4) :=
    Set.Ioc (t - δ - h) (t - δ) ×ˢ Metric.closedBall (0 : E4) (R + 1) with hbox
  set I2 : ℝ × E4 → ℝ := box.indicator fun _ => E04_A δ with hI2
  have hbm : MeasurableSet box := measurableSet_Ioc.prod measurableSet_closedBall
  have hbν : E04_nu T μ box ≤ ENNReal.ofReal h * μ (Metric.closedBall (0 : E4) (R + 1)) := by
    rw [E04_nu, hbox, Measure.prod_prod]
    refine mul_le_mul_left ?_ _
    refine (Measure.restrict_apply_le _ _).trans_eq ?_
    rw [Real.volume_Ioc]
    congr 1
    ring
  have hbtop : ENNReal.ofReal h * μ (Metric.closedBall (0 : E4) (R + 1)) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (isCompact_closedBall (0 : E4) (R + 1)).measure_lt_top.ne
  have hI1i : Integrable I1 (E04_nu T μ) :=
    (hBdμ.indicator (measurableSet_lt measurable_const measurable_norm :
      MeasurableSet {y : E4 | (n0 : ℝ) < ‖y‖})).comp_snd (volume.restrict (Set.Icc 0 T))
  have hI2i : Integrable I2 (E04_nu T μ) :=
    (integrable_indicator_iff hbm).2 (integrableOn_const (ne_top_of_le_ne_top hbtop hbν))
  have hI10 : ∀ q, 0 ≤ I1 q := fun q =>
    Set.indicator_nonneg (fun _ _ => E04_Bd_nonneg hδ _ _ _) _
  have hI20 : ∀ q, 0 ≤ I2 q := fun q => Set.indicator_nonneg (fun _ _ => hAδ0.le) _
  have hpt : ∀ᵐ q ∂m, ‖E04_psi T δ h R t z q - E04_g δ t z q‖ ≤ I1 q + I2 q := by
    filter_upwards [E04_ae_time T μ m hm] with q hq
    rw [Real.norm_eq_abs]
    unfold E04_psi
    rw [E04_eta_one hq.1 hq.2, one_mul]
    rcases le_or_gt q.1 (t - δ) with h1 | h1
    swap
    · have h0 : E04_cl ((t - δ - q.1) / h) = 0 :=
        E04_cl_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hh0.le)
      unfold E04_g
      rw [h0, zero_mul, zero_mul, ite_eq_right (not_le.2 h1), sub_zero, abs_zero]
      exact add_nonneg (hI10 q) (hI20 q)
    have hgq : E04_g δ t z q = E04_kf (max (t - q.1) δ) z q.2 := by
      unfold E04_g; rw [ite_eq_left h1]
    rw [hgq]
    set k := E04_kf (max (t - q.1) δ) z q.2 with hk
    have hk0 : 0 ≤ k := E04_kf_nonneg _ _ _
    have hkA : k ≤ E04_A δ := E04_kf_le hδ (le_max_right _ _) _ _
    have hkB : k ≤ E04_Bd δ T' a q.2 := by
      have := E04_g_le hδ hTT' hδT' ht.2 hz q hq.1
      rwa [hgq] at this
    set ρv := E04_cl ((t - δ - q.1) / h) with hρv
    set χv := E04_chi R q.2 with hχv
    have hρ0 : 0 ≤ ρv := E04_cl_nonneg _
    have hρ1 : ρv ≤ 1 := E04_cl_le _
    have hχ0 : 0 ≤ χv := E04_cl_nonneg _
    have hχ1 : χv ≤ 1 := E04_cl_le _
    have e1 : |ρv * k * χv - k| = k * (1 - χv) + (1 - ρv) * k * χv := by
      rw [abs_sub_comm, abs_of_nonneg]
      · ring
      · have h2 : ρv * k * χv ≤ 1 * k * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hρ1 hk0) hχ1 hχ0 (by positivity)
        linarith
    rw [e1]
    refine add_le_add ?_ ?_
    · by_cases hy : ‖q.2‖ ≤ R
      · rw [hχv, E04_chi_one hy, sub_self, mul_zero]
        exact hI10 q
      · have hmem : q.2 ∈ {y : E4 | (n0 : ℝ) < ‖y‖} := lt_of_le_of_lt hRn (not_le.1 hy)
        simp only [hI1]
        rw [Set.indicator_of_mem hmem]
        exact (mul_le_of_le_one_right hk0 (by linarith)).trans hkB
    · by_cases hs : t - δ - h < q.1
      · by_cases hy : ‖q.2‖ ≤ R + 1
        · have hmem : q ∈ box := ⟨⟨hs, h1⟩, mem_closedBall_zero_iff.2 hy⟩
          simp only [hI2]
          rw [Set.indicator_of_mem hmem]
          refine (mul_le_of_le_one_right (mul_nonneg (by linarith) hk0) hχ1).trans ?_
          exact (mul_le_of_le_one_left hk0 (by linarith)).trans hkA
        · rw [hχv, E04_chi_zero (not_le.1 hy).le, mul_zero]
          exact hI20 q
      · have h2 : ρv = 1 := by
          refine E04_cl_one ?_
          rw [le_div_iff₀ hh0]
          linarith [not_lt.1 hs]
        rw [h2, sub_self, zero_mul, zero_mul]
        exact hI20 q
  have h1 : ‖∫ q, (E04_psi T δ h R t z q - E04_g δ t z q) ∂m‖ ≤ ∫ q, (I1 q + I2 q) ∂m :=
    norm_integral_le_of_norm_le ((hI1i.add hI2i).mono_measure hm) hpt
  have h2 : ∫ q, (I1 q + I2 q) ∂m ≤ ∫ q, (I1 q + I2 q) ∂(E04_nu T μ) :=
    integral_mono_measure hm (Eventually.of_forall fun q => add_nonneg (hI10 q) (hI20 q))
      (hI1i.add hI2i)
  have h3 : ∫ q, I1 q ∂(E04_nu T μ)
      = T * ∫ y, {y : E4 | (n0 : ℝ) < ‖y‖}.indicator (E04_Bd δ T' a) y ∂μ := by
    rw [E04_nu, hI1, integral_fun_snd, measureReal_restrict_apply_univ,
      Real.volume_real_Icc_of_le hT.le, sub_zero, smul_eq_mul]
  have h4 : ∫ q, I2 q ∂(E04_nu T μ)
      ≤ E04_A δ * (h * (μ (Metric.closedBall (0 : E4) (R + 1))).toReal) := by
    rw [hI2, integral_indicator_const _ hbm, smul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hAδ0.le
    refine (ENNReal.toReal_mono hbtop hbν).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hh0.le]
  rw [← integral_sub hpsi (E04_g_int z hδ ht.2 μ hμ m hm), ← Real.norm_eq_abs]
  refine h1.trans (h2.trans ?_)
  rw [integral_add hI1i hI2i, h3]
  linarith

/-! ### The sources against the test functions -/

/-- The lattice points within `(R + 1) N` of the origin. -/
noncomputable def E04_S (R N : ℝ) : Finset Z4 := (E04_finite ((R + 1) * N)).toFinset

lemma E04_S_norm {R N : ℝ} (hN : 0 < N) {y : Z4} (hy : y ∈ E04_S R N) :
    ‖N⁻¹ • toE y‖ ≤ R + 1 := by
  unfold E04_S at hy
  rw [Set.Finite.mem_toFinset] at hy
  rw [E04_norm_smul hN, div_le_iff₀ hN]
  exact hy

lemma E04_chi_out {R N : ℝ} (hN : 0 < N) {y : Z4} (hy : y ∉ E04_S R N) :
    E04_chi R (N⁻¹ • toE y) = 0 := by
  unfold E04_S at hy
  rw [Set.Finite.mem_toFinset] at hy
  have h1 : (R + 1) * N < ‖toE y‖ := not_le.1 hy
  exact E04_chi_zero (by rw [E04_norm_smul hN, le_div_iff₀ hN]; exact h1.le)

lemma E04_gammaPair_sum {N R : ℝ} (hN : 0 < N) (δ T h t : ℝ) (z : E4) (J : ℕ)
    (r : ℕ → Z4 → ℝ) :
    gammaPair N J r (E04_psi T δ h R t z) = (N ^ 4)⁻¹ * ∑ m ∈ Finset.range (J + 1),
      ∑ y ∈ E04_S R N, r m y * E04_psi T δ h R t z ((m : ℝ) / N ^ 2, N⁻¹ • toE y) := by
  unfold gammaPair
  congr 1
  refine Finset.sum_congr rfl fun m _ => tsum_eq_sum fun y hy => ?_
  unfold E04_psi
  rw [E04_chi_out hN hy, mul_zero, mul_zero]

lemma E04_unif {δ T h R a M1 e : ℝ} (hδ : 0 < δ) (hT : 0 < T) (Nk : ℕ → ℝ) (hN1 : ∀ k, 1 ≤ Nk k)
    (w : ℕ → Z4 → ℝ) (hw0 : ∀ k x, 0 ≤ w k x) (r : ℕ → ℕ → Z4 → ℝ)
    (hr : ∀ k j x, 0 ≤ r k j x ∧ r k j x ≤ w k x) (γ : Measure (ℝ × E4))
    [IsLocallyFiniteMeasure γ] (hsrc : SourceTendsto Nk T r γ) (hM10 : 0 ≤ M1)
    (hmass : ∀ k, (Nk k ^ 2)⁻¹ * ∑ y ∈ E04_S R (Nk k), w k y ≤ M1) (he : 0 < e) :
    ∀ᶠ k in atTop, ∀ p ∈ Set.Icc 0 T ×ˢ Metric.closedBall (0 : E4) a,
      |gammaPair (Nk k) ⌊T * Nk k ^ 2⌋₊ (r k) (E04_psi T δ h R p.1 p.2)
        - ∫ q, E04_psi T δ h R p.1 p.2 q ∂(γ.restrict (E04_W T))| ≤ e := by
  set P : Set (ℝ × E4) := Set.Icc 0 T ×ˢ Metric.closedBall (0 : E4) a with hP
  have hPK : IsCompact P := isCompact_Icc.prod (isCompact_closedBall _ _)
  set Qc : Set (ℝ × E4) := Set.Icc (-1 : ℝ) (T + 1) ×ˢ Metric.closedBall (0 : E4) (R + 1)
    with hQc
  have hQcK : IsCompact Qc := isCompact_Icc.prod (isCompact_closedBall _ _)
  set γT : Measure (ℝ × E4) := γ.restrict (E04_W T) with hγT
  set gQ : ℝ := (γ Qc).toReal with hgQ
  have hgQ0 : 0 ≤ gQ := ENNReal.toReal_nonneg
  set τ : ℝ := e / (3 * ((T + 1) * M1 + gQ + 1)) with hτ
  have hτ0 : 0 < τ := by positivity
  have huc := (hPK.prod hQcK).uniformContinuousOn_of_continuous
    (E04_psi_cont hδ T h R).continuousOn
  obtain ⟨d, hd, hdd⟩ := Metric.uniformContinuousOn_iff_le.1 huc τ hτ0
  have hclose : ∀ p ∈ P, ∀ p' ∈ P, dist p p' < d → ∀ q,
      |E04_psi T δ h R p.1 p.2 q - E04_psi T δ h R p'.1 p'.2 q| ≤ τ := by
    intro p hp p' hp' hpp q
    by_cases hq : q ∈ Qc
    · have h' := hdd (p, q) ⟨hp, hq⟩ (p', q) ⟨hp', hq⟩ (by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hpp.le)
      rwa [Real.dist_eq] at h'
    · rw [E04_psi_out hq, E04_psi_out hq, sub_zero, abs_zero]
      exact hτ0.le
  obtain ⟨tc, htc, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded hPK.totallyBounded d hd
  have hpt : ∀ᶠ k in atTop, ∀ p ∈ tc,
      |gammaPair (Nk k) ⌊T * Nk k ^ 2⌋₊ (r k) (E04_psi T δ h R p.1 p.2)
        - ∫ q, E04_psi T δ h R p.1 p.2 q ∂γT| ≤ e / 3 := by
    refine (htf.eventually_all).2 fun p _ => ?_
    have h1 := hsrc (E04_psi T δ h R p.1 p.2) (E04_psi_compact hδ T h R _ _).1
      (E04_psi_compact hδ T h R _ _).2
    have h' := Metric.tendsto_nhds.1 h1 (e / 3) (by positivity)
    filter_upwards [h'] with k hk
    rw [Real.dist_eq] at hk
    exact hk.le
  filter_upwards [hpt] with k hk p hp
  have hN0 : 0 < Nk k := lt_of_lt_of_le one_pos (hN1 k)
  obtain ⟨p', hp', hpp⟩ := Set.mem_iUnion₂.1 (hcov hp)
  rw [Metric.mem_ball] at hpp
  have h1 : |gammaPair (Nk k) ⌊T * Nk k ^ 2⌋₊ (r k) (E04_psi T δ h R p.1 p.2)
      - gammaPair (Nk k) ⌊T * Nk k ^ 2⌋₊ (r k) (E04_psi T δ h R p'.1 p'.2)|
        ≤ τ * ((T + 1) * M1) := by
    rw [E04_gammaPair_sum hN0, E04_gammaPair_sum hN0, ← mul_sub, ← Finset.sum_sub_distrib,
      abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nk k ^ 4)⁻¹)]
    have h2 : |∑ m ∈ Finset.range (⌊T * Nk k ^ 2⌋₊ + 1),
          ((∑ y ∈ E04_S R (Nk k),
              r k m y * E04_psi T δ h R p.1 p.2 ((m : ℝ) / Nk k ^ 2, (Nk k)⁻¹ • toE y))
            - ∑ y ∈ E04_S R (Nk k),
              r k m y * E04_psi T δ h R p'.1 p'.2 ((m : ℝ) / Nk k ^ 2, (Nk k)⁻¹ • toE y))|
        ≤ ∑ _m ∈ Finset.range (⌊T * Nk k ^ 2⌋₊ + 1), τ * ∑ y ∈ E04_S R (Nk k), w k y := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (hr k m y).1, mul_comm τ]
      exact mul_le_mul (hr k m y).2 (hclose p hp p' (htc hp') hpp _) (abs_nonneg _) (hw0 k y)
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hJ : ((⌊T * Nk k ^ 2⌋₊ + 1 : ℕ) : ℝ) ≤ (T + 1) * Nk k ^ 2 := by
      have h3 := Nat.floor_le (show (0 : ℝ) ≤ T * Nk k ^ 2 by positivity)
      have h4 : (1 : ℝ) ≤ Nk k ^ 2 := one_le_pow₀ (hN1 k)
      push_cast
      linarith
    have h5 := hmass k
    have h6 : 0 ≤ ∑ y ∈ E04_S R (Nk k), w k y := Finset.sum_nonneg fun y _ => hw0 k y
    have h7 := mul_le_mul_of_nonneg_right hJ (mul_nonneg hτ0.le h6)
    refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans ?_
    have e1 : (Nk k ^ 4)⁻¹ * ((T + 1) * Nk k ^ 2 * (τ * ∑ y ∈ E04_S R (Nk k), w k y))
        = τ * ((T + 1) * ((Nk k ^ 2)⁻¹ * ∑ y ∈ E04_S R (Nk k), w k y)) := by
      field_simp
    rw [e1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (by positivity)) hτ0.le
  have h2 : |(∫ q, E04_psi T δ h R p'.1 p'.2 q ∂γT) - ∫ q, E04_psi T δ h R p.1 p.2 q ∂γT|
      ≤ τ * gQ := by
    have hi : ∀ t z, Integrable (E04_psi T δ h R t z) γT := fun t z => E04_psi_int hδ T h R t z γ
    rw [← integral_sub (hi _ _) (hi _ _)]
    have hQfin : γT Qc ≠ ∞ :=
      ne_top_of_le_ne_top hQcK.measure_lt_top.ne (Measure.restrict_apply_le _ _)
    have h3 : ‖∫ q, (E04_psi T δ h R p'.1 p'.2 q - E04_psi T δ h R p.1 p.2 q) ∂γT‖
        ≤ ∫ q, Qc.indicator (fun _ => τ) q ∂γT := by
      refine norm_integral_le_of_norm_le ?_ (Eventually.of_forall fun q => ?_)
      · exact (integrable_indicator_iff hQcK.measurableSet).2 (integrableOn_const hQfin)
      · by_cases hq : q ∈ Qc
        · rw [Set.indicator_of_mem hq, Real.norm_eq_abs, abs_sub_comm]
          exact hclose p hp p' (htc hp') hpp q
        · rw [Set.indicator_of_notMem hq, E04_psi_out hq, E04_psi_out hq, sub_zero, norm_zero]
    rw [Real.norm_eq_abs] at h3
    refine h3.trans ?_
    rw [integral_indicator_const _ hQcK.measurableSet, smul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hτ0.le
    exact ENNReal.toReal_mono hQcK.measure_lt_top.ne (Measure.restrict_apply_le _ _)
  have h3 := hk p' hp'
  have h4 : τ * ((T + 1) * M1) + τ * gQ ≤ e / 3 := by
    have h5 : τ * ((T + 1) * M1 + gQ + 1) = e / 3 := by
      rw [hτ]; field_simp
    nlinarith only [h5, hτ0]
  have h6 := abs_sub_le (gammaPair (Nk k) ⌊T * Nk k ^ 2⌋₊ (r k) (E04_psi T δ h R p.1 p.2))
    (gammaPair (Nk k) ⌊T * Nk k ^ 2⌋₊ (r k) (E04_psi T δ h R p'.1 p'.2))
    (∫ q, E04_psi T δ h R p.1 p.2 q ∂γT)
  have h7 := abs_sub_le (gammaPair (Nk k) ⌊T * Nk k ^ 2⌋₊ (r k) (E04_psi T δ h R p'.1 p'.2))
    (∫ q, E04_psi T δ h R p'.1 p'.2 q ∂γT) (∫ q, E04_psi T δ h R p.1 p.2 q ∂γT)
  linarith

/-! ### The walk sum -/

/-- The macroscopic ages. -/
noncomputable def E04_I (δ N : ℝ) (j : ℕ) : Finset ℕ := Finset.Ico ⌈δ * N ^ 2⌉₊ (j + 1)

/-- The part of the sum outside the cutoff. -/
noncomputable def E04_Tl (N R δ : ℝ) (r : ℕ → Z4 → ℝ) (j : ℕ) (x : Z4) : ℝ :=
  ∑ i ∈ E04_I δ N j, ∑' y, pk i x y * (r (j - i) y * (1 - E04_chi R (N⁻¹ • toE y)))

/-- The part inside the cutoff. -/
noncomputable def E04_Mn (N R δ : ℝ) (r : ℕ → Z4 → ℝ) (j : ℕ) (x : Z4) : ℝ :=
  ∑ i ∈ E04_I δ N j, ∑ y ∈ E04_S R N, pk i x y * (r (j - i) y * E04_chi R (N⁻¹ • toE y))

/-- The same with the continuum kernel. -/
noncomputable def E04_Me (N R δ : ℝ) (r : ℕ → Z4 → ℝ) (j : ℕ) (x : Z4) : ℝ :=
  ∑ i ∈ E04_I δ N j, ∑ y ∈ E04_S R N,
    (N ^ 4)⁻¹ * E04_kf ((i : ℝ) / N ^ 2) (N⁻¹ • toE x) (N⁻¹ • toE y)
      * (r (j - i) y * E04_chi R (N⁻¹ • toE y))

/-- The oscillating part. -/
noncomputable def E04_Al (N R δ : ℝ) (r : ℕ → Z4 → ℝ) (j : ℕ) (x : Z4) : ℝ :=
  ∑ i ∈ E04_I δ N j, ∑ y ∈ E04_S R N,
    (-1 : ℝ) ^ i * E04_sigma x y
      * ((N ^ 4)⁻¹ * E04_kf ((i : ℝ) / N ^ 2) (N⁻¹ • toE x) (N⁻¹ • toE y))
      * (r (j - i) y * E04_chi R (N⁻¹ • toE y))

lemma E04_I_mem {δ N : ℝ} {j i : ℕ} (hi : i ∈ E04_I δ N j) : δ * N ^ 2 ≤ (i : ℝ) ∧ i ≤ j := by
  unfold E04_I at hi
  rw [Finset.mem_Ico] at hi
  exact ⟨Nat.ceil_le.1 hi.1, by omega⟩

lemma E04_I_card {δ N T : ℝ} {j : ℕ} (hN : 1 ≤ N) (hj : (j : ℝ) ≤ T * N ^ 2) :
    ((E04_I δ N j).card : ℝ) ≤ (T + 1) * N ^ 2 := by
  have h1 : (E04_I δ N j).card ≤ j + 1 := by unfold E04_I; rw [Nat.card_Ico]; omega
  have h2 : ((E04_I δ N j).card : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast h1
  have h3 : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hN
  linarith

lemma E04_split {N R δ : ℝ} (hN : 0 < N) (r : ℕ → Z4 → ℝ) (j : ℕ) (x : Z4) :
    Bsum N δ r j x = E04_Tl N R δ r j x + E04_Mn N R δ r j x := by
  have h1 : Bsum N δ r j x = ∑ i ∈ E04_I δ N j, walkPow i (r (j - i)) x := by
    unfold Bsum E04_I
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Nat.ceil_le]
    exact and_comm
  rw [h1]
  unfold E04_Tl E04_Mn
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : ∑ y ∈ E04_S R N, pk i x y * (r (j - i) y * E04_chi R (N⁻¹ • toE y))
      = ∑' y, pk i x y * (r (j - i) y * E04_chi R (N⁻¹ • toE y)) :=
    (tsum_eq_sum fun y hy => by rw [E04_chi_out hN hy, mul_zero, mul_zero]).symm
  rw [h2, ← (E04_summable i x _).tsum_add (E04_summable i x _)]
  unfold walkPow
  refine tsum_congr fun y => ?_
  ring

lemma E04_farPart {δ T a e : ℝ} (hδ : 0 < δ) (hT : 0 < T) (he : 0 < e) (Nk : ℕ → ℝ)
    (hN1 : ∀ k, 1 ≤ Nk k) (w : ℕ → Z4 → ℝ) (hw : MassBounds Nk w) (r : ℕ → ℕ → Z4 → ℝ)
    (hr : ∀ k j x, 0 ≤ r k j x ∧ r k j x ≤ w k x) :
    ∃ R0 : ℝ, ∀ R : ℝ, R0 ≤ R → ∀ᶠ k in atTop, ∀ (j : ℕ) (x : Z4), (j : ℝ) ≤ T * Nk k ^ 2 →
      ‖(Nk k)⁻¹ • toE x‖ ≤ a →
      0 ≤ E04_Tl (Nk k) R δ (r k) j x ∧ E04_Tl (Nk k) R δ (r k) j x ≤ e := by
  set T' : ℝ := max T δ with hT'
  have hTT' : T ≤ T' := le_max_left _ _
  have hT'0 : 0 < T' := hδ.trans_le (le_max_right _ _)
  obtain ⟨⟨C, c, hC, hc, hgauss⟩, -⟩ := Sandpile.External.heatKernelBounds 4 (by norm_num)
  set Cd : ℝ := C * (δ ^ 2)⁻¹ * Real.exp (c * a ^ 2 / T') with hCd
  have hCd0 : 0 < Cd := by positivity
  set c' : ℝ := c / (2 * T') with hc'
  obtain ⟨R0, hR0⟩ := hw.tail c' (by positivity) (e / (Cd * (T + 1))) (by positivity)
  refine ⟨R0, fun R hRR0 => ?_⟩
  filter_upwards [hR0] with k hkt j x hjT hza
  set N : ℝ := Nk k with hN
  have hN1' : 1 ≤ N := hN1 k
  have hN0 : 0 < N := lt_of_lt_of_le one_pos hN1'
  have hχ0 : ∀ y : Z4, 0 ≤ E04_chi R (N⁻¹ • toE y) := fun y => E04_cl_nonneg _
  have hχ1 : ∀ y : Z4, E04_chi R (N⁻¹ • toE y) ≤ 1 := fun y => E04_cl_le _
  have hpk : ∀ i y, 0 ≤ pk i x y := fun i y => E04_pk_nonneg _ _ _
  refine ⟨Finset.sum_nonneg fun i _ => tsum_nonneg fun y =>
    mul_nonneg (hpk _ _) (mul_nonneg (hr k _ y).1 (by linarith [hχ1 y])), ?_⟩
  set tl : Z4 → ℝ := {x : Z4 | R0 * N < ‖toE x‖}.indicator
    (fun x => w k x * Real.exp (-c' * (‖toE x‖ / N) ^ 2)) with htl
  obtain ⟨htls, htlb⟩ := hkt
  have htl0 : ∀ y, 0 ≤ tl y := fun y =>
    Set.indicator_nonneg (fun _ _ => mul_nonneg (hw.nonneg k _) (Real.exp_pos _).le) _
  have h1 : ∀ i ∈ E04_I δ N j,
      ∑' y, pk i x y * (r k (j - i) y * (1 - E04_chi R (N⁻¹ • toE y)))
        ≤ Cd * (N ^ 4)⁻¹ * ∑' y, tl y := by
    intro i hi
    obtain ⟨hiδ, hij⟩ := E04_I_mem hi
    rw [← tsum_mul_left]
    refine (E04_summable i x _).tsum_le_tsum (fun y => ?_) (htls.mul_left _)
    by_cases hy : ‖N⁻¹ • toE y‖ ≤ R
    · rw [E04_chi_one hy, sub_self, mul_zero, mul_zero]
      exact mul_nonneg (by positivity) (htl0 y)
    have hy' : R0 * N < ‖toE y‖ := by
      have h2 := not_le.1 hy
      rw [E04_norm_smul hN0, lt_div_iff₀ hN0] at h2
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hRR0 hN0.le) h2
    have htly : tl y = w k y * Real.exp (-c' * (‖toE y‖ / N) ^ 2) := by
      rw [htl]
      exact Set.indicator_of_mem (show y ∈ {x : Z4 | R0 * N < ‖toE x‖} from hy') _
    have hiR : (0 : ℝ) < i := lt_of_lt_of_le (by positivity) hiδ
    have hi1 : 1 ≤ i := by exact_mod_cast hiR
    have hiT : (i : ℝ) ≤ T' * N ^ 2 :=
      le_trans (by exact_mod_cast hij) (hjT.trans (mul_le_mul_of_nonneg_right hTT'
        (by positivity)))
    have hp : pk i x y ≤ Cd * (N ^ 4)⁻¹ * Real.exp (-c' * (‖toE y‖ / N) ^ 2) := by
      have h2 := hgauss i hi1 x y
      refine h2.trans ?_
      have h3 : (i : ℝ) ^ (-((4 : ℕ) : ℝ) / 2) = ((i : ℝ) ^ 2)⁻¹ := by
        rw [show (-((4 : ℕ) : ℝ) / 2) = -((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg hiR.le, Real.rpow_natCast]
      have h4 : ((i : ℝ) ^ 2)⁻¹ ≤ (δ ^ 2)⁻¹ * (N ^ 4)⁻¹ := by
        rw [← mul_inv]
        refine inv_anti₀ (by positivity) ?_
        have := pow_le_pow_left₀ (show 0 ≤ δ * N ^ 2 by positivity) hiδ 2
        linarith [show δ ^ 2 * N ^ 4 = (δ * N ^ 2) ^ 2 by ring]
      have h5 : -c * Sandpile.External.latticeDist x y ^ 2 / (i : ℝ)
          ≤ c * a ^ 2 / T' + -c' * (‖toE y‖ / N) ^ 2 := by
        rw [E04_dist hN0, ← E04_norm_smul hN0]
        set y' : E4 := N⁻¹ • toE y with hy'd
        set z : E4 := N⁻¹ • toE x with hz
        have h6 : -c * (N * ‖z - y'‖) ^ 2 / (i : ℝ) ≤ -c * ‖z - y'‖ ^ 2 / T' := by
          have e1 : -c * (N * ‖z - y'‖) ^ 2 / (i : ℝ)
              = -(c * ‖z - y'‖ ^ 2 * (N ^ 2 / i)) := by ring
          have e2 : -c * ‖z - y'‖ ^ 2 / T' = -(c * ‖z - y'‖ ^ 2 * (1 / T')) := by ring
          rw [e1, e2, neg_le_neg_iff]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ hT'0 hiR]
          linarith
        refine h6.trans ?_
        have e3 : c * a ^ 2 / T' + -c' * ‖y'‖ ^ 2 = c * (a ^ 2 - ‖y'‖ ^ 2 / 2) / T' := by
          rw [hc']; field_simp; ring
        rw [e3]
        refine div_le_div_of_nonneg_right ?_ hT'0.le
        have h7 := E04_sq z y' hza
        have h8 : a ^ 2 - ‖y'‖ ^ 2 / 2 ≥ -‖z - y'‖ ^ 2 := by linarith
        have h9 := mul_le_mul_of_nonneg_left h8 hc.le
        linarith
      have h10 := Real.exp_le_exp.2 h5
      rw [Real.exp_add] at h10
      rw [h3]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left h4 hC.le) h10 (Real.exp_pos _).le
        (by positivity)).trans_eq ?_
      rw [hCd]; ring
    rw [htly]
    have h11 : r k (j - i) y * (1 - E04_chi R (N⁻¹ • toE y)) ≤ w k y :=
      (mul_le_of_le_one_right (hr k _ y).1 (by linarith [hχ0 y])).trans (hr k _ y).2
    refine (mul_le_mul hp h11 (mul_nonneg (hr k _ y).1 (by linarith [hχ1 y]))
      (by positivity)).trans_eq ?_
    ring
  have h12 : E04_Tl N R δ (r k) j x
      ≤ ((E04_I δ N j).card : ℝ) * (Cd * (N ^ 4)⁻¹ * ∑' y, tl y) := by
    unfold E04_Tl
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ h1
  have htls0 : 0 ≤ ∑' y, tl y := tsum_nonneg htl0
  refine h12.trans ((mul_le_mul_of_nonneg_right (E04_I_card hN1' hjT) (by positivity)).trans ?_)
  have e1 : (T + 1) * N ^ 2 * (Cd * (N ^ 4)⁻¹ * ∑' y, tl y)
      = Cd * (T + 1) * ((N ^ 2)⁻¹ * ∑' y, tl y) := by field_simp
  rw [e1]
  refine (mul_le_mul_of_nonneg_left htlb (by positivity)).trans_eq ?_
  field_simp

lemma E04_errPart {δ T a R M1 e : ℝ} (hδ : 0 < δ) (hT : 0 < T) (ha : 0 ≤ a) (hR : 0 ≤ R)
    (hM10 : 0 ≤ M1) (he : 0 < e) (Nk : ℕ → ℝ) (hNk : Tendsto Nk atTop atTop)
    (hN1 : ∀ k, 1 ≤ Nk k) (w : ℕ → Z4 → ℝ) (r : ℕ → ℕ → Z4 → ℝ)
    (hr : ∀ k j x, 0 ≤ r k j x ∧ r k j x ≤ w k x)
    (hmass : ∀ k, (Nk k ^ 2)⁻¹ * ∑ y ∈ E04_S R (Nk k), w k y ≤ M1) :
    ∀ᶠ k in atTop, ∀ (j : ℕ) (x : Z4), (j : ℝ) ≤ T * Nk k ^ 2 → ‖(Nk k)⁻¹ • toE x‖ ≤ a →
      |E04_Mn (Nk k) R δ (r k) j x - E04_Me (Nk k) R δ (r k) j x
        - E04_Al (Nk k) R δ (r k) j x| ≤ e := by
  set εL : ℝ := e / ((T + 1) * (M1 + 1)) with hεL
  have hεL0 : 0 < εL := by positivity
  obtain ⟨RL, hlclt⟩ := E04_parityLCLT δ (max T δ) (a + R + 1) εL hδ (le_max_right _ _)
    (by linarith) hεL0
  filter_upwards [hNk.eventually_ge_atTop RL] with k hkRL j x hjT hza
  set N : ℝ := Nk k with hN
  have hN1' : 1 ≤ N := hN1 k
  have hN0 : 0 < N := lt_of_lt_of_le one_pos hN1'
  have hχ0 : ∀ y : Z4, 0 ≤ E04_chi R (N⁻¹ • toE y) := fun y => E04_cl_nonneg _
  have hχ1 : ∀ y : Z4, E04_chi R (N⁻¹ • toE y) ≤ 1 := fun y => E04_cl_le _
  have hloc : ∀ i ∈ E04_I δ N j, ∀ y ∈ E04_S R N,
      |pk i x y - (1 + (-1 : ℝ) ^ i * E04_sigma x y)
          * ((N ^ 4)⁻¹ * E04_kf ((i : ℝ) / N ^ 2) (N⁻¹ • toE x) (N⁻¹ • toE y))|
        ≤ εL * (N ^ 4)⁻¹ := by
    intro i hi y hy
    obtain ⟨hiδ, hij⟩ := E04_I_mem hi
    refine hlclt N hkRL i x y hiδ ?_ ?_
    · exact le_trans (by exact_mod_cast hij)
        (hjT.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    · have h1 := norm_sub_le (N⁻¹ • toE x) (N⁻¹ • toE y)
      rw [← smul_sub, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hN0, inv_mul_eq_div,
        div_le_iff₀ hN0] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ hN0.le)
      have h2 := E04_S_norm hN0 hy
      linarith
  have e1 : E04_Mn N R δ (r k) j x - E04_Me N R δ (r k) j x - E04_Al N R δ (r k) j x
      = ∑ i ∈ E04_I δ N j, ∑ y ∈ E04_S R N,
        (pk i x y - (1 + (-1 : ℝ) ^ i * E04_sigma x y)
            * ((N ^ 4)⁻¹ * E04_kf ((i : ℝ) / N ^ 2) (N⁻¹ • toE x) (N⁻¹ • toE y)))
          * (r k (j - i) y * E04_chi R (N⁻¹ • toE y)) := by
    unfold E04_Mn E04_Me E04_Al
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have h1 : |E04_Mn N R δ (r k) j x - E04_Me N R δ (r k) j x - E04_Al N R δ (r k) j x|
      ≤ ∑ _i ∈ E04_I δ N j, εL * (N ^ 4)⁻¹ * ∑ y ∈ E04_S R N, w k y := by
    rw [e1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => ?_)
    rw [abs_mul, abs_of_nonneg (mul_nonneg (hr k _ y).1 (hχ0 y))]
    exact mul_le_mul (hloc i hi y hy)
      ((mul_le_of_le_one_right (hr k _ y).1 (hχ1 y)).trans (hr k _ y).2)
      (mul_nonneg (hr k _ y).1 (hχ0 y)) (by positivity)
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  have hwS : 0 ≤ ∑ y ∈ E04_S R N, w k y :=
    Finset.sum_nonneg fun y _ => (hr k 0 y).1.trans (hr k 0 y).2
  refine h1.trans ((mul_le_mul_of_nonneg_right (E04_I_card hN1' hjT) (by positivity)).trans ?_)
  have e2 : (T + 1) * N ^ 2 * (εL * (N ^ 4)⁻¹ * ∑ y ∈ E04_S R N, w k y)
      = εL * (T + 1) * ((N ^ 2)⁻¹ * ∑ y ∈ E04_S R N, w k y) := by field_simp
  rw [e2]
  refine (mul_le_mul_of_nonneg_left (hmass k) (by positivity)).trans ?_
  have e3 : εL * (T + 1) * (M1 + 1) = e := by
    rw [hεL]; field_simp
  have : 0 ≤ εL * (T + 1) := by positivity
  nlinarith only [e3, this]

lemma E04_altPart {N R δ M1 : ℝ} (hN0 : 0 < N) (hδ : 0 < δ) (r : ℕ → Z4 → ℝ) (w : Z4 → ℝ)
    (hr : ∀ j y, 0 ≤ r j y ∧ r j y ≤ w y) (hanti : ∀ y, Antitone fun j => r j y)
    (hmass : (N ^ 2)⁻¹ * ∑ y ∈ E04_S R N, w y ≤ M1) (j : ℕ) (x : Z4) :
    |E04_Al N R δ r j x| ≤ 4 * E04_A δ * M1 * (N ^ 2)⁻¹ := by
  have hπ := Real.pi_pos
  have hAδ0 := E04_A_pos hδ
  have hw0 : ∀ y, 0 ≤ w y := fun y => (hr 0 y).1.trans (hr 0 y).2
  have h1 : ∀ y ∈ E04_S R N, |∑ i ∈ E04_I δ N j,
        (-1 : ℝ) ^ i * E04_sigma x y
          * ((N ^ 4)⁻¹ * E04_kf ((i : ℝ) / N ^ 2) (N⁻¹ • toE x) (N⁻¹ • toE y))
          * (r (j - i) y * E04_chi R (N⁻¹ • toE y))|
      ≤ (N ^ 4)⁻¹ * (4 * E04_A δ) * w y := by
    intro y _
    set χv : ℝ := E04_chi R (N⁻¹ • toE y) with hχv
    have hχ0 : 0 ≤ χv := E04_cl_nonneg _
    have hχ1 : χv ≤ 1 := E04_cl_le _
    set ρv : ℝ := ‖N⁻¹ • toE x - N⁻¹ • toE y‖ with hρv
    have e1 : ∑ i ∈ E04_I δ N j, (-1 : ℝ) ^ i * E04_sigma x y
          * ((N ^ 4)⁻¹ * E04_kf ((i : ℝ) / N ^ 2) (N⁻¹ • toE x) (N⁻¹ • toE y))
          * (r (j - i) y * χv)
        = E04_sigma x y * (N ^ 4)⁻¹ * χv * ∑ i ∈ E04_I δ N j, (-1 : ℝ) ^ i *
          (4 / (Real.pi ^ 2 * ((i : ℝ) / N ^ 2) ^ 2)
            * Real.exp (-(2 * ρv ^ 2) / ((i : ℝ) / N ^ 2)) * r (j - i) y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold E04_kf
      rw [← hρv]
      ring
    have hstep : ∀ i, ⌈δ * N ^ 2⌉₊ ≤ i → δ ≤ (i : ℝ) / N ^ 2 := by
      intro i hi
      rw [le_div_iff₀ (by positivity)]
      exact Nat.ceil_le.1 hi
    have hmono : ∀ i : ℕ, (i : ℝ) / N ^ 2 ≤ ((i + 1 : ℕ) : ℝ) / N ^ 2 := by
      intro i
      exact div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)
    have hwy := hw0 y
    have h2 := E04_alt_Ico
      (fun i => 4 / (Real.pi ^ 2 * ((i : ℝ) / N ^ 2) ^ 2))
      (fun i => Real.exp (-(2 * ρv ^ 2) / ((i : ℝ) / N ^ 2)))
      (fun i => r (j - i) y) (E04_A δ) 1 (w y) ⌈δ * N ^ 2⌉₊ j
      (by positivity)
      (fun i hi _ => ⟨by positivity, E04_coef_le hδ (hstep i hi)⟩)
      (fun i hi _ => ⟨(Real.exp_pos _).le, by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity))
          (hδ.le.trans (hstep i hi))⟩)
      (fun i _ _ => ⟨(hr _ y).1, (hr _ y).2⟩)
      (fun i hi _ => by
        have h3 := hδ.trans_le (hstep i hi)
        exact E04_coef_le h3 (hmono i))
      (fun i hi _ => by
        have h3 := hδ.trans_le (hstep i hi)
        refine Real.exp_le_exp.2 ?_
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (by positivity) h3 (hmono i))
      (fun i _ hij => hanti y (show j - (i + 1) ≤ j - i by omega))
    change |∑ i ∈ E04_I δ N j, (-1 : ℝ) ^ i *
          (4 / (Real.pi ^ 2 * ((i : ℝ) / N ^ 2) ^ 2)
            * Real.exp (-(2 * ρv ^ 2) / ((i : ℝ) / N ^ 2)) * r (j - i) y)|
        ≤ 4 * (E04_A δ * 1 * w y) at h2
    rw [e1, abs_mul, abs_mul, abs_mul, E04_sigma_abs, one_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N ^ 4)⁻¹), abs_of_nonneg hχ0]
    refine (mul_le_mul (mul_le_of_le_one_right (by positivity) hχ1) h2 (abs_nonneg _)
      (by positivity)).trans_eq ?_
    ring
  have h3 : |E04_Al N R δ r j x| ≤ ∑ y ∈ E04_S R N, (N ^ 4)⁻¹ * (4 * E04_A δ) * w y := by
    unfold E04_Al
    rw [Finset.sum_comm]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h1)
  rw [← Finset.mul_sum] at h3
  have e2 : (N ^ 4)⁻¹ * (4 * E04_A δ) * ∑ y ∈ E04_S R N, w y
      = 4 * E04_A δ * (N ^ 2)⁻¹ * ((N ^ 2)⁻¹ * ∑ y ∈ E04_S R N, w y) := by
    field_simp
  rw [e2] at h3
  refine h3.trans ((mul_le_mul_of_nonneg_left hmass (by positivity)).trans_eq ?_)
  ring

lemma E04_mainPart {N R δ T h M1 : ℝ} (hN0 : 0 < N) (hδ : 0 < δ) (hT : 0 < T) (hh0 : 0 < h)
    (r : ℕ → Z4 → ℝ) (w : Z4 → ℝ) (hr : ∀ j y, 0 ≤ r j y ∧ r j y ≤ w y)
    (hmass : (N ^ 2)⁻¹ * ∑ y ∈ E04_S R N, w y ≤ M1) (j : ℕ) (x : Z4)
    (hjT : (j : ℝ) ≤ T * N ^ 2) :
    |E04_Me N R δ r j x - gammaPair N ⌊T * N ^ 2⌋₊ r
        (E04_psi T δ h R ((j : ℝ) / N ^ 2) (N⁻¹ • toE x))|
      ≤ (h * E04_A δ + E04_A δ * (N ^ 2)⁻¹) * M1 := by
  have hAδ0 := E04_A_pos hδ
  have hw0 : ∀ y, 0 ≤ w y := fun y => (hr 0 y).1.trans (hr 0 y).2
  have hwS : 0 ≤ ∑ y ∈ E04_S R N, w y := Finset.sum_nonneg fun y _ => hw0 y
  set z : E4 := N⁻¹ • toE x with hz
  set t : ℝ := (j : ℝ) / N ^ 2 with ht
  set J : ℕ := ⌊T * N ^ 2⌋₊ with hJ
  set i0 : ℕ := ⌈δ * N ^ 2⌉₊ with hi0
  set L : ℕ := j + 1 - i0 with hL
  set χ : Z4 → ℝ := fun y => E04_chi R (N⁻¹ • toE y) with hχ
  have hχ0 : ∀ y, 0 ≤ χ y := fun y => E04_cl_nonneg _
  have hχ1 : ∀ y, χ y ≤ 1 := fun y => E04_cl_le _
  have hjJ : j ≤ J := (Nat.le_floor_iff (show (0 : ℝ) ≤ T * N ^ 2 by positivity)).2 hjT
  have hLJ : Finset.range L ⊆ Finset.range (J + 1) := Finset.range_mono (by omega)
  have hMe' : E04_Me N R δ r j x = (N ^ 4)⁻¹ * ∑ m ∈ Finset.range (J + 1), ∑ y ∈ E04_S R N,
      if m < L then r m y * χ y * E04_kf (t - (m : ℝ) / N ^ 2) z (N⁻¹ • toE y) else 0 := by
    have h1 : E04_Me N R δ r j x = ∑ m ∈ Finset.range L, ∑ y ∈ E04_S R N,
        (N ^ 4)⁻¹ * (r m y * χ y * E04_kf (t - (m : ℝ) / N ^ 2) z (N⁻¹ • toE y)) := by
      unfold E04_Me E04_I
      rw [← hi0]
      refine Finset.sum_nbij' (fun i => j - i) (fun m => j - m) ?_ ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_Ico] at hi
        rw [Finset.mem_range, hL]; omega
      · intro m hm
        rw [Finset.mem_range, hL] at hm
        rw [Finset.mem_Ico]; omega
      · intro i hi
        rw [Finset.mem_Ico] at hi
        omega
      · intro m hm
        rw [Finset.mem_range, hL] at hm
        omega
      · intro i hi
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mem_Ico] at hi
        have hij : i ≤ j := by omega
        have e1 : t - ((j - i : ℕ) : ℝ) / N ^ 2 = (i : ℝ) / N ^ 2 := by
          rw [ht, Nat.cast_sub hij]; ring
        rw [e1]
        simp only [hχ, hz]
        ring
    rw [h1, Finset.mul_sum, ← Finset.sum_subset hLJ]
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [ite_eq_left (Finset.mem_range.1 hm)]
    · intro m _ hm
      rw [Finset.mem_range] at hm
      rw [Finset.sum_congr rfl fun y _ => ite_eq_right hm, Finset.sum_const_zero, mul_zero]
  set strip : Finset ℕ := (Finset.range (J + 1)).filter fun m =>
    t - δ - h < (m : ℝ) / N ^ 2 ∧ (m : ℝ) / N ^ 2 ≤ t - δ with hstrip
  have hstripcard : (strip.card : ℝ) ≤ h * N ^ 2 + 1 := by
    refine E04_card strip ((t - δ - h) * N ^ 2) (h * N ^ 2) (by positivity) fun m hm => ?_
    rw [hstrip, Finset.mem_filter] at hm
    have h1 := hm.2.1
    have h2 := hm.2.2
    rw [lt_div_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ (by positivity)] at h2
    exact ⟨h1, by linarith⟩
  have hterm : ∀ m ∈ Finset.range (J + 1), ∀ y ∈ E04_S R N,
      |(if m < L then r m y * χ y * E04_kf (t - (m : ℝ) / N ^ 2) z (N⁻¹ • toE y) else 0)
        - r m y * E04_psi T δ h R t z ((m : ℝ) / N ^ 2, N⁻¹ • toE y)|
      ≤ if m ∈ strip then w y * E04_A δ else 0 := by
    intro m hm y _
    have hsT : (m : ℝ) / N ^ 2 ≤ T := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : m ≤ J := by
        rw [Finset.mem_range] at hm; omega
      exact (Nat.le_floor_iff (show (0 : ℝ) ≤ T * N ^ 2 by positivity)).1 h1
    have hmL : m < L ↔ (m : ℝ) / N ^ 2 ≤ t - δ := by
      have h1 : m < L ↔ i0 + m ≤ j := by omega
      rw [h1, ht, div_le_iff₀ (by positivity : (0 : ℝ) < N ^ 2), sub_mul,
        div_mul_cancel₀ _ (by positivity : (N ^ 2 : ℝ) ≠ 0)]
      constructor
      · intro h'
        have h2 : (i0 : ℝ) + m ≤ j := by exact_mod_cast h'
        have h3 : δ * N ^ 2 ≤ (i0 : ℝ) := Nat.le_ceil _
        linarith
      · intro h'
        have hmj : m ≤ j := by
          have : (m : ℝ) ≤ j := le_trans h' (by
            have : 0 ≤ δ * N ^ 2 := by positivity
            linarith)
          exact_mod_cast this
        have h2 : i0 ≤ j - m := by
          rw [hi0, Nat.ceil_le, Nat.cast_sub hmj]
          linarith
        omega
    unfold E04_psi
    dsimp only
    rw [E04_eta_one (by positivity) hsT, one_mul]
    set s : ℝ := (m : ℝ) / N ^ 2 with hs
    rcases lt_or_ge (t - δ) s with h1 | h1
    · have h0 : E04_cl ((t - δ - s) / h) = 0 :=
        E04_cl_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hh0.le)
      rw [ite_eq_right (by rw [hmL]; exact not_le.2 h1), h0, zero_mul, zero_mul, mul_zero, sub_zero,
        abs_zero]
      split
      · exact mul_nonneg (hw0 y) hAδ0.le
      · exact le_rfl
    have hmax : max (t - s) δ = t - s := max_eq_left (by linarith)
    rw [ite_eq_left (hmL.2 h1), hmax]
    set v := E04_kf (t - s) z (N⁻¹ • toE y) with hv
    have hv0 : 0 ≤ v := E04_kf_nonneg _ _ _
    have hvA : v ≤ E04_A δ := E04_kf_le hδ (by linarith) _ _
    set ρv := E04_cl ((t - δ - s) / h) with hρv
    have hρ0 : 0 ≤ ρv := E04_cl_nonneg _
    have hρ1 : ρv ≤ 1 := E04_cl_le _
    have e1 : r m y * χ y * v - r m y * (ρv * v * E04_chi R (N⁻¹ • toE y))
        = r m y * ((1 - ρv) * v * χ y) := by
      simp only [hχ]; ring
    have hprod : 0 ≤ (1 - ρv) * v * χ y :=
      mul_nonneg (mul_nonneg (by linarith) hv0) (hχ0 y)
    rw [e1, abs_of_nonneg (mul_nonneg (hr m y).1 hprod)]
    split
    · refine mul_le_mul (hr m y).2 ?_ hprod (hw0 y)
      refine (mul_le_of_le_one_right (mul_nonneg (by linarith) hv0) (hχ1 y)).trans ?_
      exact (mul_le_of_le_one_left hv0 (by linarith)).trans hvA
    · rename_i hns
      have h2 : ¬ t - δ - h < s := fun h2 => hns (by
        rw [hstrip, Finset.mem_filter]
        exact ⟨hm, h2, h1⟩)
      have h3 : ρv = 1 := by
        refine E04_cl_one ?_
        rw [le_div_iff₀ hh0]
        linarith [not_lt.1 h2]
      rw [h3, sub_self, zero_mul, zero_mul, mul_zero]
  have h1 : |E04_Me N R δ r j x - gammaPair N J r (E04_psi T δ h R t z)|
      ≤ (N ^ 4)⁻¹ * ∑ m ∈ Finset.range (J + 1),
        ∑ y ∈ E04_S R N, (if m ∈ strip then w y * E04_A δ else 0) := by
    rw [hMe', E04_gammaPair_sum hN0, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N ^ 4)⁻¹)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => hterm m hm y hy)
  have h2 : ∑ m ∈ Finset.range (J + 1), ∑ y ∈ E04_S R N,
        (if m ∈ strip then w y * E04_A δ else 0)
      = (strip.card : ℝ) * ((∑ y ∈ E04_S R N, w y) * E04_A δ) := by
    have h3 : ∀ m ∈ Finset.range (J + 1),
        ∑ y ∈ E04_S R N, (if m ∈ strip then w y * E04_A δ else 0)
          = if m ∈ strip then (∑ y ∈ E04_S R N, w y) * E04_A δ else 0 := by
      intro m _
      split
      · rw [Finset.sum_mul]
      · rw [Finset.sum_const_zero]
    rw [Finset.sum_congr rfl h3, Finset.sum_ite_mem,
      Finset.inter_eq_right.2 (by rw [hstrip]; exact Finset.filter_subset _ _),
      Finset.sum_const, nsmul_eq_mul]
  rw [h2] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hstripcard
    (mul_nonneg hwS hAδ0.le)) (by positivity)).trans ?_)
  have e1 : (N ^ 4)⁻¹ * ((h * N ^ 2 + 1) * ((∑ y ∈ E04_S R N, w y) * E04_A δ))
      = (h * E04_A δ + E04_A δ * (N ^ 2)⁻¹) * ((N ^ 2)⁻¹ * ∑ y ∈ E04_S R N, w y) := by
    field_simp
  rw [e1]
  exact mul_le_mul_of_nonneg_left hmass (by positivity)

/-! ### The theorem -/

theorem E04_macroTimes_holds : E04_macroTimes := by
  intro Nk hNk hN1 μ hμ w hw r hr hanti T hT γ hγ hsrc hdom δ hδ
  have : IsLocallyFiniteMeasure μ := hμ.1
  set T' : ℝ := max T δ with hT'
  have hTT' : T ≤ T' := le_max_left _ _
  have hδT' : δ ≤ T' := le_max_right _ _
  have hT'0 : 0 < T' := hδ.trans_le hδT'
  have hAδ0 := E04_A_pos hδ
  set γT : Measure (ℝ × E4) := γ.restrict (E04_W T) with hγT
  have hγν : γT ≤ E04_nu T μ := E04_timeSpace μ T ▸ hdom
  have hBg : ∀ t z, t ≤ T → Bcont δ γ t z = ∫ q, E04_g δ t z q ∂γT :=
    fun t z ht => E04_Bcont_eq z hδ γ ht
  refine ⟨?_, ?_, ?_⟩
  · exact (E04_cont hδ μ hμ γT hγν).congr fun p hp => hBg p.1 p.2 hp.1.2
  · intro t ht z
    rw [hBg t z ht.2]
    exact integral_nonneg (E04_g_nonneg δ t z)
  intro K hK ε hε
  obtain ⟨a0, ha0⟩ := hK.isBounded.subset_closedBall (0 : E4)
  set a : ℝ := max a0 0 with ha
  have ha00 : 0 ≤ a := le_max_right _ _
  have hKa : ∀ z ∈ K, ‖z‖ ≤ a := fun z hz =>
    (mem_closedBall_zero_iff.1 (ha0 hz)).trans (le_max_left _ _)
  set e8 : ℝ := ε / 8 with he8
  have he80 : 0 < e8 := by positivity
  -- the radius of the cutoff
  obtain ⟨R0, hfar⟩ := E04_farPart (a := a) hδ hT he80 Nk hN1 w hw r hr
  obtain ⟨n0, hn0⟩ := E04_tail_exists μ hμ (T := T) a hδ hT'0 he80
  set R : ℝ := max (n0 : ℝ) (max R0 0) with hR
  have hRn : (n0 : ℝ) ≤ R := le_max_left _ _
  have hRR0 : R0 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR00 : 0 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  -- the local mass
  obtain ⟨C1, hC1⟩ := hw.compact (E04_chi (R + 1)) (E04_chi_cont _) (E04_chi_support _)
  set M1 : ℝ := |C1| with hM1
  have hM10 : 0 ≤ M1 := abs_nonneg _
  have hmass : ∀ k, (Nk k ^ 2)⁻¹ * ∑ y ∈ E04_S R (Nk k), w k y ≤ M1 := by
    intro k
    have hN0 : 0 < Nk k := lt_of_lt_of_le one_pos (hN1 k)
    refine (E04_mass hN0 (w k) (hw.nonneg k) (R + 1) _ fun y hy => E04_S_norm hN0 hy).trans ?_
    exact (le_abs_self _).trans ((hC1 k).trans (le_abs_self _))
  -- the width of the strip
  set mb : ℝ := (μ (Metric.closedBall (0 : E4) (R + 1))).toReal with hmb
  have hmb0 : 0 ≤ mb := ENNReal.toReal_nonneg
  set hh : ℝ := e8 / (E04_A δ * M1 + E04_A δ * mb + 1) with hhh
  have hden : 0 < E04_A δ * M1 + E04_A δ * mb + 1 := by positivity
  have hh0 : 0 < hh := div_pos he80 hden
  have hhM : hh * E04_A δ * M1 ≤ e8 ∧ E04_A δ * (hh * mb) ≤ e8 := by
    have h1 : hh * (E04_A δ * M1 + E04_A δ * mb + 1) = e8 := by
      rw [hhh, div_mul_cancel₀ _ hden.ne']
    have h2 : 0 ≤ hh * (E04_A δ * M1) := by positivity
    have h3 : 0 ≤ hh * (E04_A δ * mb) := by positivity
    constructor
    · nlinarith only [h1, h3, hh0]
    · nlinarith only [h1, h2, hh0]
  have hunif := E04_unif (a := a) (h := hh) (R := R) hδ hT Nk hN1 w hw.nonneg r hr γ hsrc hM10
    hmass he80
  have herr := E04_errPart (δ := δ) hδ hT ha00 hR00 hM10 he80 Nk hNk hN1 w r hr hmass
  have hsmall : ∀ᶠ k in atTop, 4 * E04_A δ * M1 * (Nk k ^ 2)⁻¹ ≤ e8 := by
    have h1 : Tendsto (fun k => 4 * E04_A δ * M1 * (Nk k ^ 2)⁻¹) atTop
        (𝓝 (4 * E04_A δ * M1 * 0)) :=
      (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp hNk)).const_mul _
    rw [mul_zero] at h1
    exact h1.eventually_le_const he80
  filter_upwards [hsmall, hunif, herr, hfar R hRR0] with k hkalt hku hke hkf j hj x hx
  have hN1' : 1 ≤ Nk k := hN1 k
  have hN0 : 0 < Nk k := lt_of_lt_of_le one_pos hN1'
  set z : E4 := (Nk k)⁻¹ • toE x with hz
  set t : ℝ := (j : ℝ) / Nk k ^ 2 with ht
  have hza : ‖z‖ ≤ a := hKa z hx
  have hjT : (j : ℝ) ≤ T * Nk k ^ 2 :=
    (Nat.le_floor_iff (show (0 : ℝ) ≤ T * Nk k ^ 2 by positivity)).1 hj
  have htT : t ∈ Set.Icc 0 T := by
    refine ⟨by positivity, ?_⟩
    rw [ht, div_le_iff₀ (by positivity)]
    exact hjT
  have h1 := abs_le.1 (hke j x hjT hza)
  have h2 := abs_le.1 ((E04_altPart hN0 hδ (r k) (w k) (hr k) (hanti k) (hmass k) j x).trans hkalt)
  have h3 := abs_le.1 (E04_mainPart (R := R) (h := hh) hN0 hδ hT hh0 (r k) (w k) (hr k)
    (hmass k) j x hjT)
  have h4 := abs_le.1 (hku (t, z) ⟨htT, mem_closedBall_zero_iff.2 hza⟩)
  have h5 := abs_le.1 (E04_contDiff hδ hT hh0 hTT' hδT' μ hμ γT hγν htT hza
    (E04_psi_int hδ T hh R t z γ) hRn hn0 hhM.2)
  have h6 := hkf j x hjT hza
  have h7 : (hh * E04_A δ + E04_A δ * (Nk k ^ 2)⁻¹) * M1 ≤ 2 * e8 := by
    have h8 : 0 ≤ E04_A δ * M1 * (Nk k ^ 2)⁻¹ := by positivity
    linarith [hhM.1, show (hh * E04_A δ + E04_A δ * (Nk k ^ 2)⁻¹) * M1
        = hh * E04_A δ * M1 + E04_A δ * M1 * (Nk k ^ 2)⁻¹ by ring,
      show 4 * E04_A δ * M1 * (Nk k ^ 2)⁻¹ = 4 * (E04_A δ * M1 * (Nk k ^ 2)⁻¹) by ring]
  rw [E04_split (R := R) hN0, hBg t z htT.2, abs_le]
  have h9 : ε = 8 * e8 := by rw [he8]; ring
  rw [← hz, ← ht] at h3
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2,
    h6.1, h6.2]

end D4
