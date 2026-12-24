/-
Activated random walk in dimension one: most scales are regular (lines 1338-1355).
-/
import PairedD1.Common.ModelMeasure
import PairedD1.RunningMaxima.Statements

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace ArwHyper.RunningMaxima

open ArwHyper ArwHyper.Paths

/-- The least confidence asked for by the pair of inputs `(a, c)` with the value `val`, on an
interval of length `r` around the end values `u`, `w`. -/
noncomputable def ManyPiece_g (q : ℝ → ℝ) (K r u w a c : ℝ) (val : ℝ × ℝ) : ℝ :=
  bigger (val.1 - (a - c) / r, val.2 - (c - a) / r) / (K * q r)
    - Real.log (2 + (|a - u| + |c - w|) / (r * q r))

/-- `Z_i(A)` of line 1333, with the supremum over rational arguments. -/
noncomputable def ManyPiece_Z (q : ℝ → ℝ) (K r u w : ℝ) (v : ℚ × ℚ → ℝ × ℝ) : ℝ≥0∞ :=
  max 1 (⨆ p : ℚ × ℚ, ENNReal.ofReal (ManyPiece_g q K r u w p.1 p.2 (v p)))

lemma ManyPiece_Z_meas {Y : Type*} [MeasurableSpace Y] (q : ℝ → ℝ) (K r u w : ℝ)
    (v : Y → ℚ × ℚ → ℝ × ℝ) (hv : ∀ p, Measurable fun y => v y p) :
    Measurable fun y => ManyPiece_Z q K r u w (v y) := by
  refine measurable_const.max (Measurable.iSup fun p => Measurable.ennreal_ofReal ?_)
  have h : Continuous fun val : ℝ × ℝ => ManyPiece_g q K r u w p.1 p.2 val := by
    unfold ManyPiece_g bigger
    fun_prop
  exact h.measurable.comp (hv p)

/-- A bound at rational inputs holds at all inputs, by continuity from strictly below. -/
lemma ManyPiece_ext (q : ℝ → ℝ) (K r u w z : ℝ) (hr : 0 < r) (hq : 0 < q r)
    (val : ℝ → ℝ → ℝ × ℝ)
    (hb : ∀ a c : ℝ, Tendsto (fun p : ℝ × ℝ => val p.1 p.2) (𝓝[Iio a ×ˢ Iio c] (a, c))
      (𝓝 (val a c)))
    (h : ∀ p : ℚ × ℚ, ManyPiece_g q K r u w p.1 p.2 (val p.1 p.2) ≤ z) (a c : ℝ) :
    ManyPiece_g q K r u w a c (val a c) ≤ z := by
  obtain ⟨S, hS⟩ : ∃ S : Set (ℝ × ℝ), S = (Iio a ×ˢ Iio c)
      ∩ range (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) := ⟨_, rfl⟩
  have h1 : Iio a ×ˢ Iio c ⊆ closure S := by
    rw [hS]
    exact (Rat.denseRange_cast.prodMap Rat.denseRange_cast).open_subset_closure_inter
      (isOpen_Iio.prod isOpen_Iio)
  have h2 : (a, c) ∈ closure (Iio a ×ˢ Iio c) := by
    rw [closure_prod_eq, closure_Iio, closure_Iio]
    exact ⟨self_mem_Iic, self_mem_Iic⟩
  have hne : (𝓝[S] (a, c)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (closure_minimal h1 isClosed_closure h2)
  have hg : Continuous fun y : (ℝ × ℝ) × (ℝ × ℝ) => ManyPiece_g q K r u w y.1.1 y.1.2 y.2 := by
    unfold ManyPiece_g bigger
    refine Continuous.sub (by fun_prop) (Continuous.log (by fun_prop) fun y => ne_of_gt ?_)
    have : 0 < r * q r := mul_pos hr hq
    positivity
  have ht : Tendsto (fun p : ℝ × ℝ => (p, val p.1 p.2)) (𝓝[S] (a, c)) (𝓝 ((a, c), val a c)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds
      ((hb a c).mono_left (nhdsWithin_mono _ (hS ▸ inter_subset_left)))
  refine le_of_tendsto ((hg.tendsto ((a, c), val a c)).comp ht) ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [hS] at hp
  obtain ⟨-, s, rfl⟩ := hp
  exact h s

/-- The exponential moment of a variable with an exponential tail. -/
lemma ManyPiece_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ≥0∞) (hZ : Measurable Z) (K : ℝ) (hK : 0 < K)
    (htail : ∀ t : ℝ, 1 ≤ t → P {ω | ENNReal.ofReal t < Z ω} ≤ ENNReal.ofReal (K * Real.exp (-t))) :
    (∀ᵐ ω ∂P, Z ω ≠ ∞) ∧ Integrable (fun ω => Real.exp ((Z ω).toReal / 2)) P ∧
      ∫ ω, Real.exp ((Z ω).toReal / 2) ∂P
        ≤ Real.exp (1 / 2) + K * (1 - Real.exp (-(1 / 2)))⁻¹ := by
  have hfin : P {ω | Z ω = ∞} = 0 := by
    refine le_antisymm ?_ bot_le
    have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal (K * Real.exp (-t))) atTop (𝓝 0) := by
      have h := ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul K)
      rwa [mul_zero, ENNReal.ofReal_zero] at h
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    refine (measure_mono fun ω (hω : Z ω = ∞) => ?_).trans (htail t ht)
    change ENNReal.ofReal t < Z ω
    rw [hω]; exact ENNReal.ofReal_lt_top
  have hae : ∀ᵐ ω ∂P, Z ω ≠ ∞ := by
    rw [ae_iff]
    simpa only [ne_eq, not_not] using hfin
  have hx1 : Real.exp (-(1 / 2)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num)
  have hgeo : Summable fun n : ℕ => K * Real.exp (-(1 / 2)) ^ n :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hx1).mul_left K
  have hM0 : 0 ≤ Real.exp (1 / 2) + K * (1 - Real.exp (-(1 / 2)))⁻¹ := by
    have : 0 < 1 - Real.exp (-(1 / 2)) := by linarith
    positivity
  have hmeas : Measurable fun ω => Real.exp ((Z ω).toReal / 2) :=
    Real.measurable_exp.comp (hZ.ennreal_toReal.div_const 2)
  have hset : ∀ n : ℕ, MeasurableSet {ω | ENNReal.ofReal ((n : ℝ) + 1) < Z ω} :=
    fun n => measurableSet_lt measurable_const hZ
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp ((Z ω).toReal / 2))
      ≤ ENNReal.ofReal (Real.exp (1 / 2))
        + ∑' n : ℕ, {ω | ENNReal.ofReal ((n : ℝ) + 1) < Z ω}.indicator
          (fun _ => ENNReal.ofReal (Real.exp (((n : ℝ) + 2) / 2))) ω := by
    intro ω
    rcases le_or_gt (Z ω).toReal 1 with h1 | h1
    · exact le_add_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith)))
    have htop : Z ω ≠ ∞ := fun h => by
      rw [h, ENNReal.toReal_top] at h1
      linarith
    obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (Z ω).toReal := ⟨_, rfl⟩
    rw [← hz] at h1 ⊢
    have hc2 : 2 ≤ ⌈z⌉₊ := Nat.lt_ceil.2 (by simpa using h1)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ⌈z⌉₊ = n + 2 := ⟨⌈z⌉₊ - 2, by omega⟩
    have hup : z ≤ (n : ℝ) + 2 := by
      have h := Nat.le_ceil z
      rw [hn] at h
      exact_mod_cast h
    have hlow : (n : ℝ) + 1 < z := by
      have h := Nat.ceil_lt_add_one (show 0 ≤ z by linarith)
      rw [hn] at h
      push_cast at h
      linarith
    have hmem : ω ∈ {ω | ENNReal.ofReal ((n : ℝ) + 1) < Z ω} := by
      change ENNReal.ofReal ((n : ℝ) + 1) < Z ω
      rw [← ENNReal.ofReal_toReal htop, ← hz]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hlow
    refine le_add_left (le_trans ?_ (ENNReal.le_tsum n))
    rw [indicator_of_mem hmem]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
  have hlin : ∫⁻ ω, ENNReal.ofReal (Real.exp ((Z ω).toReal / 2)) ∂P
      ≤ ENNReal.ofReal (Real.exp (1 / 2) + K * (1 - Real.exp (-(1 / 2)))⁻¹) := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_tsum fun n => (measurable_const.indicator (hset n)).aemeasurable]
    have hterm : ∀ n : ℕ, ∫⁻ ω, {ω | ENNReal.ofReal ((n : ℝ) + 1) < Z ω}.indicator
        (fun _ => ENNReal.ofReal (Real.exp (((n : ℝ) + 2) / 2))) ω ∂P
        ≤ ENNReal.ofReal (K * Real.exp (-(1 / 2)) ^ n) := by
      intro n
      rw [lintegral_indicator_const (hset n)]
      refine (mul_le_mul le_rfl (htail ((n : ℝ) + 1) (by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith)) bot_le bot_le).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_left_comm,
        ← Real.exp_add]
      congr 3
      ring
    refine (add_le_add le_rfl (ENNReal.tsum_le_tsum hterm)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hgeo, tsum_mul_left,
      tsum_geometric_of_lt_one (Real.exp_pos _).le hx1,
      ← ENNReal.ofReal_add (Real.exp_pos _).le]
    have : 0 < 1 - Real.exp (-(1 / 2)) := by linarith
    positivity
  have hnn : 0 ≤ᵐ[P] fun ω => Real.exp ((Z ω).toReal / 2) :=
    Eventually.of_forall fun ω => (Real.exp_pos _).le
  refine ⟨hae, ⟨hmeas.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hnn]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hM0 hlin

/-- The sum of the weighted sums over the first `N + 1` scales, lines 1346-1348. -/
lemma ManyPiece_weights (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) (N : ℕ) (z : ℕ → ℝ≥0∞) :
    ∑ k ∈ Finset.range (N + 1), ∑' n : ℕ, ENNReal.ofReal (ρ ^ n) * z (k + n)
      ≤ ENNReal.ofReal (1 - ρ)⁻¹ * ∑' i : ℕ, ENNReal.ofReal (ρ ^ (i - N)) * z i := by
  have hshift : ∀ k : ℕ, ∑' n : ℕ, ENNReal.ofReal (ρ ^ n) * z (k + n)
      = ∑' i : ℕ, if k ≤ i then ENNReal.ofReal (ρ ^ (i - k)) * z i else 0 := by
    intro k
    have hsupp : Function.support (fun i : ℕ => if k ≤ i then
        ENNReal.ofReal (ρ ^ (i - k)) * z i else 0) ⊆ range (fun n => k + n) := by
      intro i hi
      by_cases h : k ≤ i
      · exact ⟨i - k, by change k + (i - k) = i; omega⟩
      · exact absurd (ite_eq_right h) hi
    rw [← (add_right_injective k).tsum_eq hsupp]
    refine tsum_congr fun n => ?_
    rw [ite_eq_left (Nat.le_add_right k n), Nat.add_sub_cancel_left]
  simp only [hshift]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  have hreal : ∑ k ∈ Finset.range (min N i + 1), ρ ^ (i - k) ≤ (1 - ρ)⁻¹ * ρ ^ (i - N) := by
    have e : ∑ k ∈ Finset.range (min N i + 1), ρ ^ (i - k)
        = ρ ^ (i - N) * ∑ k ∈ Finset.range (min N i + 1), ρ ^ k := by
      rw [← Finset.sum_range_reflect (fun k => ρ ^ k), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [← pow_add]
      congr 1
      omega
    rw [e, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg h0.le _)
    rw [← tsum_geometric_of_lt_one h0.le h1]
    exact (summable_geometric_of_lt_one h0.le h1).sum_le_tsum _ fun k _ => pow_nonneg h0.le k
  have hfil : (Finset.range (N + 1)).filter (fun k => k ≤ i) = Finset.range (min N i + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter, hfil, ← Finset.sum_mul,
    ← ENNReal.ofReal_sum_of_nonneg fun k _ => pow_nonneg h0.le _, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.2 (by linarith))]
  exact mul_le_mul (ENNReal.ofReal_le_ofReal hreal) le_rfl bot_le bot_le

/-- The sum of the weights, line 1350. -/
lemma ManyPiece_total (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) (N n : ℕ) :
    ∑ k ∈ Finset.range n, ρ ^ (k - N) ≤ (N : ℝ) + 1 + (1 - ρ)⁻¹ := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.2 (Nat.le_add_left n (N + 1)))
    fun k _ _ => pow_nonneg h0.le _).trans ?_
  rw [Finset.sum_range_add]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [Finset.sum_congr rfl fun k hk => ?_, Finset.sum_const, Finset.card_range, nsmul_one]
    · push_cast; ring
    · rw [Finset.mem_range] at hk
      rw [show k - N = 0 by omega, pow_zero]
  · rw [← tsum_geometric_of_lt_one h0.le h1]
    refine (Finset.sum_le_sum fun k _ => ?_).trans
      ((summable_geometric_of_lt_one h0.le h1).sum_le_tsum (Finset.range n)
        fun k _ => pow_nonneg h0.le k)
    exact pow_le_pow_of_le_one h0.le h1.le (by omega)

theorem ManyPiece_holds : ManyPiece := by
  intro Ω _ P _ F G q κ hU K hK htail m' ξ hξ
  have hF := hU.family
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (2 : ℝ) ^ (-(9 / 20 : ℝ)) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; exact Real.rpow_pos_of_pos two_pos _
  have hρ1 : ρ < 1 := by
    rw [hρ]; exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ, Cb = (1 - ρ)⁻¹ := ⟨_, rfl⟩
  have hCb0 : 0 < Cb := by rw [hCb]; exact inv_pos.2 (by linarith)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ∑' n : ℕ, ρ ^ n * (2 * ((n : ℝ) + 1)) := ⟨_, rfl⟩
  have hEsum : Summable fun n : ℕ => ρ ^ n * (2 * ((n : ℝ) + 1)) := by
    have hn : ‖ρ‖ < 1 := by rwa [Real.norm_of_nonneg hρ0.le]
    have h := ((summable_pow_mul_geometric_of_norm_lt_one 1 hn).add
      (summable_geometric_of_lt_one hρ0.le hρ1)).mul_left 2
    refine h.congr fun n => ?_
    ring
  have hE0 : 0 ≤ E := by rw [hE]; exact tsum_nonneg fun n => by positivity
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℝ,
      M0 = Real.exp (1 / 2) + K * (1 - Real.exp (-(1 / 2)))⁻¹ := ⟨_, rfl⟩
  have hM01 : 1 ≤ M0 := by
    have hx1 : Real.exp (-(1 / 2)) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num)
    have h1 : 0 < 1 - Real.exp (-(1 / 2)) := by linarith
    have h2 : 1 ≤ Real.exp (1 / 2) := Real.one_le_exp (by norm_num)
    have h3 : 0 ≤ K * (1 - Real.exp (-(1 / 2)))⁻¹ := by positivity
    rw [hM0]; linarith
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = 2 * Cb * (2 * (m' : ℝ) + 5 + M0) / ξ := ⟨_, rfl⟩
  have hC10 : 0 < C1 := by
    rw [hC1]
    have : 0 < 2 * (m' : ℝ) + 5 + M0 := by positivity
    positivity
  refine ⟨25 * Real.exp (M0 * (1 + Cb)), 1, C1 + E, 3, by positivity, one_pos, fun L hL => ?_⟩
  -- the intervals
  have hr0 : ∀ i : ℕ, (0 : ℝ) < (dyad (i + 1) : ℝ) := fun i => by
    unfold dyad; push_cast; positivity
  have hd1 : ∀ i : ℕ, (dyad i : ℝ) ≤ 1 := fun i => by
    unfold dyad; push_cast; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hlen : ∀ i : ℕ, (dyad i : ℝ) - (dyad (i + 1) : ℝ) = (dyad (i + 1) : ℝ) := fun i => by
    unfold dyad; push_cast; ring
  have hmono : ∀ a b : ℕ, a < b → dyad b < dyad a := fun a b h =>
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) h
  have hlt : ∀ i : ℕ, dyad (i + 1) < dyad i := fun i => hmono _ _ (Nat.lt_succ_self i)
  have hq : ∀ i : ℕ, 0 < q (dyad (i + 1) : ℝ) := fun i => hF.q_pos _ (hr0 i)
  have hqr : ∀ i : ℕ, (dyad (i + 1) : ℝ) ≤ q (dyad (i + 1) : ℝ) := by
    intro i
    have h := (hU.ratio _ 1 (hr0 i) (hd1 (i + 1))).1
    rw [div_one, hU.one, div_one] at h
    refine le_trans ?_ h
    have h' := Real.rpow_le_rpow_of_exponent_ge (hr0 i) (hd1 (i + 1))
      (show (11 / 20 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at h'
  -- the variables
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ → ℝ → ℝ → Ω → ℝ≥0∞, Z = fun i α β ω =>
      ManyPiece_Z q K (dyad (i + 1) : ℝ) (α + β * (dyad (i + 1) : ℝ)) (α + β * (dyad i : ℝ))
        (fun p => (F (dyad (i + 1)) (dyad i) p.1 p.2 ω, G (dyad (i + 1)) (dyad i) p.1 p.2 ω)) :=
    ⟨_, rfl⟩
  have hZm : ∀ i α β, Measurable (Z i α β) := by
    intro i α β
    rw [hZ]
    refine ManyPiece_Z_meas q K _ _ _ _ fun p => ?_
    exact ((hF.measF _ _ (hlt i)).comp
        (measurable_const.prodMk measurable_id : Measurable fun ω : Ω =>
          (((p.1 : ℝ), (p.2 : ℝ)), ω))).prodMk
      ((hF.measG _ _ (hlt i)).comp
        (measurable_const.prodMk measurable_id : Measurable fun ω : Ω =>
          (((p.1 : ℝ), (p.2 : ℝ)), ω)))
  have hZ1 : ∀ i α β ω, 1 ≤ Z i α β ω := fun i α β ω => by
    rw [hZ]; exact le_max_left _ _
  have hZtail : ∀ i α β, ∀ t : ℝ, 1 ≤ t →
      P {ω | ENNReal.ofReal t < Z i α β ω} ≤ ENNReal.ofReal (K * Real.exp (-t)) := by
    intro i α β t ht
    refine (measure_mono fun ω hω => ?_).trans (htail (dyad (i + 1)) (dyad i) (hlt i)
      (α + β * (dyad (i + 1) : ℝ)) (α + β * (dyad i : ℝ)) t ht)
    have h : ENNReal.ofReal t < Z i α β ω := hω
    rw [hZ] at h
    rcases lt_max_iff.1 h with h | h
    · exact absurd h (not_lt.2 (by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal ht))
    obtain ⟨p, hp⟩ := lt_iSup_iff.1 h
    have hp' := (ENNReal.ofReal_lt_ofReal_iff'.1 hp).1
    refine ⟨p.1, p.2, ?_⟩
    unfold ManyPiece_g at hp'
    have hKq : 0 < K * q (dyad (i + 1) : ℝ) := mul_pos hK (hq i)
    have h2 := (lt_div_iff₀ hKq).1 (lt_sub_iff_add_lt.1 hp')
    unfold resid
    rw [hlen i]
    rwa [mul_comm] at h2
  have hmom := fun i α β => ManyPiece_moment P (Z i α β) (hZm i α β) K hK (hZtail i α β)
  -- the almost sure event
  have hgood : ∀ᵐ ω ∂P, ∀ i : ℕ, (∀ a c : ℝ,
      Tendsto (fun p : ℝ × ℝ => (F (dyad (i + 1)) (dyad i) p.1 p.2 ω,
          G (dyad (i + 1)) (dyad i) p.1 p.2 ω)) (𝓝[Iio a ×ˢ Iio c] (a, c))
        (𝓝 (F (dyad (i + 1)) (dyad i) a c ω, G (dyad (i + 1)) (dyad i) a c ω)))
      ∧ Z i 0 0 ω ≠ ∞ := by
    rw [ae_all_iff]
    intro i
    exact (hF.fromBelow _ _ (hlt i)).and (hmom i 0 0).1
  -- moving the line
  have hmove : ∀ i α β α' β' ω, Z i α β ω ≤ Z i α' β' ω + ENNReal.ofReal (Real.log (1 +
      (|α + β * (dyad (i + 1) : ℝ) - (α' + β' * (dyad (i + 1) : ℝ))|
          + |α + β * (dyad i : ℝ) - (α' + β' * (dyad i : ℝ))|)
        / ((dyad (i + 1) : ℝ) * q (dyad (i + 1) : ℝ)))) := by
    intro i α β α' β' ω
    rw [hZ]
    refine max_le ((le_max_left _ _).trans (le_add_right le_rfl)) (iSup_le fun p => ?_)
    refine le_trans ?_ (add_le_add ((le_iSup (fun p : ℚ × ℚ => ENNReal.ofReal (ManyPiece_g q K
      (dyad (i + 1) : ℝ) (α' + β' * (dyad (i + 1) : ℝ)) (α' + β' * (dyad i : ℝ)) p.1 p.2
      (F (dyad (i + 1)) (dyad i) p.1 p.2 ω, G (dyad (i + 1)) (dyad i) p.1 p.2 ω))) p).trans
      (le_max_right _ _)) le_rfl)
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    unfold ManyPiece_g
    have hD : 0 < (dyad (i + 1) : ℝ) * q (dyad (i + 1) : ℝ) := mul_pos (hr0 i) (hq i)
    generalize (dyad (i + 1) : ℝ) * q (dyad (i + 1) : ℝ) = D at hD ⊢
    generalize hu : α + β * (dyad (i + 1) : ℝ) = u
    generalize hu' : α' + β' * (dyad (i + 1) : ℝ) = u'
    generalize hw : α + β * (dyad i : ℝ) = w
    generalize hw' : α' + β' * (dyad i : ℝ) = w'
    have h1 : |(p.1 : ℝ) - u'| ≤ |(p.1 : ℝ) - u| + |u - u'| := abs_sub_le _ _ _
    have h2 : |(p.2 : ℝ) - w'| ≤ |(p.2 : ℝ) - w| + |w - w'| := abs_sub_le _ _ _
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = |(p.1 : ℝ) - u| + |(p.2 : ℝ) - w| := ⟨_, rfl⟩
    obtain ⟨X', hX'⟩ : ∃ X' : ℝ, X' = |(p.1 : ℝ) - u'| + |(p.2 : ℝ) - w'| := ⟨_, rfl⟩
    obtain ⟨e, he⟩ : ∃ e : ℝ, e = |u - u'| + |w - w'| := ⟨_, rfl⟩
    rw [← hX, ← hX', ← he]
    have hXX : X' ≤ X + e := by rw [hX, hX', he]; linarith
    have hX0 : 0 ≤ X := by rw [hX]; positivity
    have hX'0 : 0 ≤ X' := by rw [hX']; positivity
    have he0 : 0 ≤ e := by rw [he]; positivity
    have hlog : Real.log (2 + X' / D) ≤ Real.log (2 + X / D) + Real.log (1 + e / D) := by
      have ha : 0 ≤ X / D := div_nonneg hX0 hD.le
      have hb : 0 ≤ e / D := div_nonneg he0 hD.le
      have hc : 0 ≤ X' / D := div_nonneg hX'0 hD.le
      rw [← Real.log_mul (by positivity) (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      have h3 : X' / D ≤ X / D + e / D := by
        rw [← add_div]; exact div_le_div_of_nonneg_right hXX hD.le
      nlinarith [mul_nonneg ha hb]
    linarith
  have hZfin : ∀ ω, (∀ i, Z i 0 0 ω ≠ ∞) → ∀ i α β, Z i α β ω ≠ ∞ := by
    intro ω h i α β
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h i, ENNReal.ofReal_ne_top⟩)
      (hmove i α β 0 0 ω)
  -- the mesh
  obtain ⟨j0, hj0⟩ : ∃ j0 : ℕ, j0 = ⌈(L : ℝ) / 200⌉₊ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = L / 16 - j0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = L ^ m' * 4 ^ L + 1 := ⟨_, rfl⟩
  obtain ⟨Mesh, hMesh⟩ : ∃ Mesh : Finset (ℤ × ℤ),
      Mesh = Finset.Icc (-(B : ℤ)) B ×ˢ Finset.Icc (-(B : ℤ)) B := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = C1 * (ξ * L) / Cb := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℤ × ℤ → ℕ → Ω → ℝ, T = fun k n ω => ∑ i ∈ Finset.range n,
      ρ ^ (i - N) * (Z (j0 + i) (k.1 / 4 ^ L) (k.2 / 4 ^ L) ω).toReal := ⟨_, rfl⟩
  have hTmono : ∀ k, Monotone fun n => {ω | s ≤ T k n ω} := by
    intro k n n' h ω hω
    have hω' : s ≤ T k n ω := hω
    change s ≤ T k n' ω
    refine hω'.trans ?_
    rw [hT]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h)
      fun i _ _ => mul_nonneg (pow_nonneg hρ0.le _) ENNReal.toReal_nonneg
  -- the tail of the weighted sum on one mesh line
  have hline : ∀ k n, P {ω | s ≤ T k n ω}
      ≤ ENNReal.ofReal (Real.exp (M0 * ((L : ℝ) + 1 + Cb) - s / 2)) := by
    intro k n
    obtain ⟨α, hα⟩ : ∃ α : ℝ, α = k.1 / 4 ^ L := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = k.2 / 4 ^ L := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m : Fin n → ℕ, m = fun i => j0 + (n - (i.1 + 1)) := ⟨_, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p : Fin (n + 1) → ℚ, p = fun t => dyad (j0 + (n - t.1)) := ⟨_, rfl⟩
    have hpm : StrictMono p := by
      intro a b h
      have h' : a.1 < b.1 := h
      have hb := b.2
      rw [hp]
      exact hmono _ _ (by omega)
    have hsub : ∀ i : Fin n, p i.castSucc ≤ dyad (m i + 1) ∧ dyad (m i + 1) < dyad (m i)
        ∧ dyad (m i) ≤ p i.succ := by
      intro i
      have hi := i.2
      refine ⟨le_of_eq ?_, hlt _, le_of_eq ?_⟩
      · rw [hp, hm]
        change dyad (j0 + (n - i.1)) = dyad (j0 + (n - (i.1 + 1)) + 1)
        congr 1
        omega
      · rw [hp, hm]
        rfl
    obtain ⟨X, hX⟩ : ∃ X : Fin n → Ω → ℝ,
        X = fun i ω => ρ ^ (m i - j0 - N) * (Z (m i) α β ω).toReal := ⟨_, rfl⟩
    have hXm : ∀ i, Measurable (X i) := fun i => by
      rw [hX]; exact (hZm _ _ _).ennreal_toReal.const_mul _
    have hind : iIndepFun X P := by
      have h := (hF.indep n p hpm).comp
        (fun (i : Fin n) f => ρ ^ (m i - j0 - N) * (ManyPiece_Z q K (dyad (m i + 1) : ℝ)
          (α + β * (dyad (m i + 1) : ℝ)) (α + β * (dyad (m i) : ℝ))
          (fun w => f ⟨(dyad (m i + 1), dyad (m i)), hsub i⟩ w.1 w.2)).toReal)
        (fun i => by
          refine ((ManyPiece_Z_meas q K _ _ _ _ fun w => ?_).ennreal_toReal).const_mul _
          exact (measurable_pi_apply (w.2 : ℝ)).comp ((measurable_pi_apply (w.1 : ℝ)).comp
            (measurable_pi_apply _)))
      rw [hX, hZ]
      exact h
    have hw1 : ∀ i : Fin n, ρ ^ (m i - j0 - N) ≤ 1 := fun i => pow_le_one₀ hρ0.le hρ1.le
    have hpt : ∀ (i : Fin n) ω, Real.exp (1 / 2 * X i ω)
        ≤ ρ ^ (m i - j0 - N) * Real.exp ((Z (m i) α β ω).toReal / 2)
          + (1 - ρ ^ (m i - j0 - N)) := by
      intro i ω
      have hv0 : 0 ≤ ρ ^ (m i - j0 - N) := pow_nonneg hρ0.le _
      have h := convexOn_exp.2 (mem_univ ((Z (m i) α β ω).toReal / 2)) (mem_univ (0 : ℝ)) hv0
        (sub_nonneg.2 (hw1 i)) (by ring)
      simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
      refine le_of_eq_of_le ?_ h
      rw [hX]
      congr 1
      ring
    have hint : ∀ i, Integrable (fun ω => Real.exp (1 / 2 * X i ω)) P := by
      intro i
      refine Integrable.mono' (((hmom (m i) α β).2.1.const_mul (ρ ^ (m i - j0 - N))).add
        (integrable_const (1 - ρ ^ (m i - j0 - N))))
        (Real.measurable_exp.comp ((hXm i).const_mul _)).aestronglyMeasurable
        (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, Real.abs_exp]
      exact hpt i ω
    have hmgf : ∀ i, mgf (X i) P (1 / 2) ≤ Real.exp (M0 * ρ ^ (m i - j0 - N)) := by
      intro i
      have hv0 : 0 ≤ ρ ^ (m i - j0 - N) := pow_nonneg hρ0.le _
      have hi1 := (hmom (m i) α β).2.1.const_mul (ρ ^ (m i - j0 - N))
      have h := integral_mono (hint i) (hi1.add (integrable_const (1 - ρ ^ (m i - j0 - N))))
        (hpt i)
      rw [integral_add' hi1 (integrable_const _), integral_const_mul, integral_const,
        probReal_univ, one_smul] at h
      refine h.trans (le_trans ?_ (Real.add_one_le_exp _))
      have h2 := mul_le_mul_of_nonneg_left (hmom (m i) α β).2.2 hv0
      rw [← hM0] at h2
      nlinarith
    have hsumX : ∀ ω, (∑ i, X i) ω = T k n ω := by
      intro ω
      rw [Finset.sum_apply, hT, hX, hm, hα, hβ]
      dsimp only
      rw [Fin.sum_univ_eq_sum_range (fun i => ρ ^ (j0 + (n - (i + 1)) - j0 - N)
        * (Z (j0 + (n - (i + 1))) (k.1 / 4 ^ L) (k.2 / 4 ^ L) ω).toReal),
        ← Finset.sum_range_reflect (fun i => ρ ^ (i - N)
          * (Z (j0 + i) (k.1 / 4 ^ L) (k.2 / 4 ^ L) ω).toReal)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.add_sub_cancel_left, show n - (i + 1) = n - 1 - i by omega]
    have hprod : mgf (∑ i, X i) P (1 / 2) ≤ Real.exp (M0 * ((L : ℝ) + 1 + Cb)) := by
      rw [hind.mgf_sum hXm]
      refine (Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) fun i _ => hmgf i).trans ?_
      rw [← Real.exp_sum, Real.exp_le_exp, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have e : ∑ i : Fin n, ρ ^ (m i - j0 - N) = ∑ i ∈ Finset.range n, ρ ^ (i - N) := by
        rw [hm]
        dsimp only
        rw [Fin.sum_univ_eq_sum_range (fun i => ρ ^ (j0 + (n - (i + 1)) - j0 - N)),
          ← Finset.sum_range_reflect (fun i => ρ ^ (i - N))]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.add_sub_cancel_left, show n - (i + 1) = n - 1 - i by omega]
      rw [e, hCb]
      refine (ManyPiece_total ρ hρ0 hρ1 N n).trans ?_
      have : (N : ℝ) ≤ L := by
        have : N ≤ L := by omega
        exact_mod_cast this
      linarith
    have hsint := hind.integrable_exp_mul_sum hXm (s := Finset.univ) (t := 1 / 2)
      fun i _ => hint i
    have hch := measure_ge_le_exp_mul_mgf (μ := P) (X := ∑ i, X i) s (t := 1 / 2)
      (by norm_num) hsint
    have hset : {ω | s ≤ T k n ω} = {ω | s ≤ (∑ i, X i) ω} := by
      ext ω
      change s ≤ T k n ω ↔ s ≤ (∑ i, X i) ω
      rw [hsumX]
    rw [hset, ← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (hch.trans ?_)
    refine (mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add]
    congr 1
    ring
  -- every bad environment has a bad mesh line
  have hincl : ∀ᵐ ω ∂P, ω ∈ {ω | ∃ α β : ℝ, |α| + |β| ≤ (L : ℝ) ^ m' ∧
      ξ * L < ({j : ℕ | j ∈ scales L ∧ ¬ Regular F G q K α β (C1 + E) j ω}.ncard : ℝ)} →
      ω ∈ ⋃ k ∈ Mesh, ⋃ n, {ω | s ≤ T k n ω} := by
    filter_upwards [hgood] with ω hg hω
    obtain ⟨α, β, hab, hcount⟩ := hω
    have hfin := hZfin ω fun i => (hg i).2
    obtain ⟨k, hk⟩ : ∃ k : ℤ × ℤ, k = (⌊α * 4 ^ L⌋, ⌊β * 4 ^ L⌋) := ⟨_, rfl⟩
    have h4 : (0 : ℝ) < 4 ^ L := by positivity
    have hclose : ∀ x : ℝ, |x - (⌊x * 4 ^ L⌋ : ℝ) / 4 ^ L| ≤ 1 / 4 ^ L := by
      intro x
      have e : x - (⌊x * 4 ^ L⌋ : ℝ) / 4 ^ L = (x * 4 ^ L - ⌊x * 4 ^ L⌋) / 4 ^ L := by
        field_simp
      have h1 := Int.floor_le (x * 4 ^ L)
      have h2 := Int.lt_floor_add_one (x * 4 ^ L)
      rw [e, abs_of_nonneg (div_nonneg (by linarith) h4.le)]
      exact div_le_div_of_nonneg_right (by linarith) h4.le
    have hmem : k ∈ Mesh := by
      have hbox : ∀ x : ℝ, |x| ≤ (L : ℝ) ^ m' → ⌊x * 4 ^ L⌋ ∈ Finset.Icc (-(B : ℤ)) B := by
        intro x hx
        have h := abs_le.1 hx
        have hBr : (B : ℝ) = (L : ℝ) ^ m' * 4 ^ L + 1 := by rw [hB]; push_cast; ring
        have hu : x * 4 ^ L ≤ (L : ℝ) ^ m' * 4 ^ L := mul_le_mul_of_nonneg_right h.2 h4.le
        have hl : -((L : ℝ) ^ m') * 4 ^ L ≤ x * 4 ^ L := mul_le_mul_of_nonneg_right h.1 h4.le
        have h1 := Int.floor_le (x * 4 ^ L)
        have h2 := Int.lt_floor_add_one (x * 4 ^ L)
        rw [Finset.mem_Icc]
        constructor
        · have : ((-(B : ℤ) : ℤ) : ℝ) ≤ (⌊x * 4 ^ L⌋ : ℝ) := by
            push_cast; rw [hBr]; linarith
          exact_mod_cast this
        · have : (⌊x * 4 ^ L⌋ : ℝ) ≤ ((B : ℤ) : ℝ) := by
            push_cast; rw [hBr]; linarith
          exact_mod_cast this
      rw [hMesh, hk, Finset.mem_product]
      exact ⟨hbox α (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hab),
        hbox β (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hab)⟩
    obtain ⟨α', hα'⟩ : ∃ α' : ℝ, α' = k.1 / 4 ^ L := ⟨_, rfl⟩
    obtain ⟨β', hβ'⟩ : ∃ β' : ℝ, β' = k.2 / 4 ^ L := ⟨_, rfl⟩
    have hdα : |α - α'| ≤ 1 / 4 ^ L := by rw [hα', hk]; exact hclose α
    have hdβ : |β - β'| ≤ 1 / 4 ^ L := by rw [hβ', hk]; exact hclose β
    obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ → ℕ → ℝ≥0∞, W = fun a b j =>
        ∑' n : ℕ, ENNReal.ofReal (ρ ^ n) * Z (j + n) a b ω := ⟨_, rfl⟩
    -- a scale that is not regular has a large weighted sum
    have hreg : ∀ j : ℕ, ¬ Regular F G q K α β (C1 + E) j ω →
        ENNReal.ofReal (C1 + E) < W α β j := by
      intro j hj
      refine lt_of_not_ge fun hle => hj ?_
      have hle' : ∑' n : ℕ, ENNReal.ofReal (ρ ^ n) * Z (j + n) α β ω
          ≤ ENNReal.ofReal (C1 + E) := by rw [hW] at hle; exact hle
      have hterm : ∀ n : ℕ, ENNReal.ofReal (ρ ^ n) * Z (j + n) α β ω
          = ENNReal.ofReal (ρ ^ n * (Z (j + n) α β ω).toReal) := fun n => by
        rw [ENNReal.ofReal_mul (pow_nonneg hρ0.le _), ENNReal.ofReal_toReal (hfin _ _ _)]
      have hnn : ∀ n : ℕ, 0 ≤ ρ ^ n * (Z (j + n) α β ω).toReal :=
        fun n => mul_nonneg (pow_nonneg hρ0.le _) ENNReal.toReal_nonneg
      have htop : ∑' n : ℕ, ENNReal.ofReal (ρ ^ n) * Z (j + n) α β ω ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle'
      have hsum : Summable fun n : ℕ => ρ ^ n * (Z (j + n) α β ω).toReal := by
        refine (ENNReal.summable_toReal htop).congr fun n => ?_
        rw [hterm, ENNReal.toReal_ofReal (hnn n)]
      have hρn : ∀ n : ℕ, (2 : ℝ) ^ (-(9 / 20 : ℝ) * n) = ρ ^ n := fun n => by
        rw [hρ, Real.rpow_mul_natCast zero_le_two]
      refine ⟨fun i => (Z i α β ω).toReal, fun i _ => ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [← ENNReal.toReal_one]
        exact ENNReal.toReal_mono (hfin _ _ _) (hZ1 _ _ _ _)
      · intro a c
        have h := ManyPiece_ext q K (dyad (i + 1) : ℝ) (α + β * (dyad (i + 1) : ℝ))
          (α + β * (dyad i : ℝ)) (Z i α β ω).toReal (hr0 i) (hq i)
          (fun a c => (F (dyad (i + 1)) (dyad i) a c ω, G (dyad (i + 1)) (dyad i) a c ω))
          (hg i).1 (fun p => by
            have h1 : ENNReal.ofReal (ManyPiece_g q K (dyad (i + 1) : ℝ)
                (α + β * (dyad (i + 1) : ℝ)) (α + β * (dyad i : ℝ)) p.1 p.2
                (F (dyad (i + 1)) (dyad i) p.1 p.2 ω, G (dyad (i + 1)) (dyad i) p.1 p.2 ω))
                ≤ Z i α β ω := by
              rw [hZ]
              exact le_trans (le_iSup (fun p : ℚ × ℚ => ENNReal.ofReal (ManyPiece_g q K
                (dyad (i + 1) : ℝ) (α + β * (dyad (i + 1) : ℝ)) (α + β * (dyad i : ℝ)) p.1 p.2
                (F (dyad (i + 1)) (dyad i) p.1 p.2 ω, G (dyad (i + 1)) (dyad i) p.1 p.2 ω))) p)
                (le_max_right _ _)
            exact (ENNReal.ofReal_le_iff_le_toReal (hfin _ _ _)).1 h1) a c
        unfold ManyPiece_g at h
        have hKq : 0 < K * q (dyad (i + 1) : ℝ) := mul_pos hK (hq i)
        have h2 := (div_le_iff₀ hKq).1 (sub_le_iff_le_add.1 h)
        unfold resid Dq
        rw [hlen i]
        rwa [mul_comm] at h2
      · exact hsum.congr fun n => by rw [hρn]
      · have e : ∑' n : ℕ, (2 : ℝ) ^ (-(9 / 20 : ℝ) * n) * (Z (j + n) α β ω).toReal
            = ∑' n : ℕ, ρ ^ n * (Z (j + n) α β ω).toReal := tsum_congr fun n => by rw [hρn]
        rw [e, ← ENNReal.ofReal_le_ofReal_iff (add_nonneg hC10.le hE0),
          ENNReal.ofReal_tsum_of_nonneg hnn hsum]
        exact le_of_eq_of_le (tsum_congr fun n => (hterm n).symm) hle'
    -- the mesh line has a large weighted sum at the same scale
    have htrans : ∀ j : ℕ, j ≤ L / 16 → W α β j ≤ W α' β' j + ENNReal.ofReal E := by
      intro j hj
      have herr : ∀ n : ℕ, Z (j + n) α β ω
          ≤ Z (j + n) α' β' ω + ENNReal.ofReal (2 * ((n : ℝ) + 1)) := by
        intro n
        refine (hmove (j + n) α β α' β' ω).trans
          (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
        obtain ⟨i, hi⟩ : ∃ i : ℕ, i = j + n := ⟨_, rfl⟩
        rw [← hi]
        have hend : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
            |α + β * x - (α' + β' * x)| ≤ 2 * (1 / 4 ^ L) := by
          intro x hx0 hx1
          have e : α + β * x - (α' + β' * x) = (α - α') + (β - β') * x := by ring
          rw [e]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_nonneg hx0, two_mul]
          exact add_le_add hdα ((mul_le_of_le_one_right (abs_nonneg _) hx1).trans hdβ)
        have he := add_le_add (hend _ (hr0 i).le (hd1 (i + 1)))
          (hend (dyad i : ℝ) (by unfold dyad; push_cast; positivity) (hd1 i))
        have hD : (1 / 4 : ℝ) ^ (i + 1) ≤ (dyad (i + 1) : ℝ) * q (dyad (i + 1) : ℝ) := by
          have h1 : (1 / 4 : ℝ) ^ (i + 1)
              = (dyad (i + 1) : ℝ) * (dyad (i + 1) : ℝ) := by
            unfold dyad
            push_cast
            rw [← mul_pow]
            norm_num
          rw [h1]
          exact mul_le_mul_of_nonneg_left (hqr i) (hr0 i).le
        have hD0 : 0 < (dyad (i + 1) : ℝ) * q (dyad (i + 1) : ℝ) := mul_pos (hr0 i) (hq i)
        have hquot : (|α + β * (dyad (i + 1) : ℝ) - (α' + β' * (dyad (i + 1) : ℝ))|
              + |α + β * (dyad i : ℝ) - (α' + β' * (dyad i : ℝ))|)
            / ((dyad (i + 1) : ℝ) * q (dyad (i + 1) : ℝ)) ≤ 4 ^ n := by
          rw [div_le_iff₀ hD0]
          refine he.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hD (by positivity)))
          have hpow : (4 : ℝ) ^ (i + 2) ≤ 4 ^ n * 4 ^ L := by
            rw [← pow_add]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          rw [div_pow (1 : ℝ), one_pow, mul_one_div ((4 : ℝ) ^ n), le_div_iff₀ (by positivity)]
          have e : (2 * (1 / 4 ^ L) + 2 * (1 / 4 ^ L)) * (4 : ℝ) ^ (i + 1)
              = 4 ^ (i + 2) / 4 ^ L := by
            rw [pow_succ (4 : ℝ) (i + 1)]
            ring
          rw [e, div_le_iff₀ h4]
          exact hpow
        have hq0 : 0 ≤ (|α + β * (dyad (i + 1) : ℝ) - (α' + β' * (dyad (i + 1) : ℝ))|
              + |α + β * (dyad i : ℝ) - (α' + β' * (dyad i : ℝ))|)
            / ((dyad (i + 1) : ℝ) * q (dyad (i + 1) : ℝ)) :=
          div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hD0.le
        have h4n : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
        refine (Real.log_le_log (by linarith) (show _ ≤ (2 : ℝ) * 4 ^ n by linarith)).trans ?_
        rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
        have h2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
          linarith
        have h44 : Real.log 4 ≤ 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          push_cast
          linarith
        have h5 := mul_le_mul_of_nonneg_left h44 (Nat.cast_nonneg (α := ℝ) n)
        linarith
      rw [hW]
      dsimp only
      have hEe : ENNReal.ofReal E
          = ∑' n : ℕ, ENNReal.ofReal (ρ ^ n) * ENNReal.ofReal (2 * ((n : ℝ) + 1)) := by
        rw [hE, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hEsum]
        exact tsum_congr fun n => ENNReal.ofReal_mul (pow_nonneg hρ0.le _)
      rw [hEe, ← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun n => ?_
      rw [← mul_add]
      exact mul_le_mul le_rfl (herr n) bot_le bot_le
    have hbig : ∀ j : ℕ, j ≤ L / 16 → ¬ Regular F G q K α β (C1 + E) j ω →
        ENNReal.ofReal C1 < W α' β' j := by
      intro j hj hnr
      have h := (hreg j hnr).trans_le (htrans j hj)
      rw [ENNReal.ofReal_add hC10.le hE0] at h
      exact (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).1 h
    -- count the scales
    classical
    obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = (Finset.range (N + 1)).filter
        fun i => ENNReal.ofReal C1 < W α' β' (j0 + i) := ⟨_, rfl⟩
    have hsubset : {j : ℕ | j ∈ scales L ∧ ¬ Regular F G q K α β (C1 + E) j ω}
        ⊆ ↑(S.image fun i => j0 + i) := by
      rintro j ⟨hj, hnr⟩
      unfold scales at hj
      rw [Finset.mem_Icc, ← hj0] at hj
      rw [Finset.coe_image]
      refine ⟨j - j0, ?_, by change j0 + (j - j0) = j; omega⟩
      have e : j0 + (j - j0) = j := by omega
      rw [hS, Finset.mem_coe, Finset.mem_filter, Finset.mem_range, e]
      exact ⟨by omega, hbig j hj.2 hnr⟩
    have hcard : ξ * L < (S.card : ℝ) := by
      refine hcount.trans_le ?_
      have h := ncard_le_ncard hsubset (Finset.finite_toSet _)
      rw [ncard_coe_finset] at h
      exact_mod_cast h.trans Finset.card_image_le
    have hs0 : 0 ≤ s := by
      rw [hs]
      have : 0 ≤ ξ * (L : ℝ) := by positivity
      exact div_nonneg (mul_nonneg hC10.le this) hCb0.le
    have hTbig : ENNReal.ofReal s
        < ∑' i : ℕ, ENNReal.ofReal (ρ ^ (i - N)) * Z (j0 + i) α' β' ω := by
      have h1 : ENNReal.ofReal (C1 * (ξ * L)) < ∑ i ∈ Finset.range (N + 1), W α' β' (j0 + i) := by
        have h2 : ENNReal.ofReal (C1 * (ξ * L)) < ENNReal.ofReal (C1 * S.card) :=
          (ENNReal.ofReal_lt_ofReal_iff (mul_pos hC10
            (lt_of_le_of_lt (by positivity) hcard))).2 (mul_lt_mul_of_pos_left hcard hC10)
        refine h2.trans_le ?_
        have h3 : ∑ _i ∈ S, ENNReal.ofReal C1 ≤ ∑ i ∈ S, W α' β' (j0 + i) :=
          Finset.sum_le_sum fun i hi => by
            rw [hS, Finset.mem_filter] at hi
            exact hi.2.le
        rw [Finset.sum_const, nsmul_eq_mul] at h3
        rw [mul_comm, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        refine h3.trans (Finset.sum_le_sum_of_subset ?_)
        rw [hS]; exact Finset.filter_subset _ _
      have h4' := ManyPiece_weights ρ hρ0 hρ1 N fun i => Z (j0 + i) α' β' ω
      rw [← hCb] at h4'
      have h5 : ∑ i ∈ Finset.range (N + 1), W α' β' (j0 + i)
          = ∑ k ∈ Finset.range (N + 1),
              ∑' n : ℕ, ENNReal.ofReal (ρ ^ n) * Z (j0 + (k + n)) α' β' ω := by
        rw [hW]
        dsimp only
        simp only [add_assoc]
      have h6 := h1.trans_le (h5.le.trans h4')
      have e : ENNReal.ofReal (C1 * (ξ * L)) = ENNReal.ofReal Cb * ENNReal.ofReal s := by
        rw [← ENNReal.ofReal_mul hCb0.le, hs]
        congr 1
        field_simp
      rw [e] at h6
      exact lt_of_not_ge fun h => (not_lt.2 (mul_le_mul le_rfl h bot_le bot_le)) h6
    rw [ENNReal.tsum_eq_iSup_nat] at hTbig
    obtain ⟨n, hn⟩ := lt_iSup_iff.1 hTbig
    refine mem_iUnion₂.2 ⟨k, hmem, mem_iUnion.2 ⟨n, ?_⟩⟩
    have e : ∑ i ∈ Finset.range n, ENNReal.ofReal (ρ ^ (i - N)) * Z (j0 + i) α' β' ω
        = ENNReal.ofReal (T k n ω) := by
      rw [hT]
      dsimp only
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ =>
        mul_nonneg (pow_nonneg hρ0.le _) ENNReal.toReal_nonneg]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hα', ← hβ', ENNReal.ofReal_mul (pow_nonneg hρ0.le _),
        ENNReal.ofReal_toReal (hfin _ _ _)]
    rw [e] at hn
    exact (ENNReal.ofReal_lt_ofReal_iff'.1 hn).1.le
  -- the union bound
  have hcardM : (Mesh.card : ℝ) ≤ 25 * Real.exp ((2 * (m' : ℝ) + 4) * L) := by
    have h1 : Mesh.card = (2 * B + 1) * (2 * B + 1) := by
      have h : (Finset.Icc (-(B : ℤ)) B).card = 2 * B + 1 := by
        rw [Int.card_Icc]; omega
      rw [hMesh, Finset.card_product, h]
    have hA : 1 ≤ L ^ m' * 4 ^ L :=
      Nat.one_le_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (by omega)) (pow_ne_zero _ (by omega)))
    have h2 : 2 * B + 1 ≤ 5 * (L ^ m' * 4 ^ L) := by
      rw [hB]; omega
    have h3 : ((2 * B + 1 : ℕ) : ℝ) ≤ 5 * Real.exp (((m' : ℝ) + 2) * L) := by
      have h4 : ((2 * B + 1 : ℕ) : ℝ) ≤ 5 * ((L : ℝ) ^ m' * 4 ^ L) := by
        have := (Nat.cast_le (α := ℝ)).2 h2
        push_cast at this ⊢
        exact this
      refine h4.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have h5 : (L : ℝ) ≤ Real.exp L := by
        have := Real.add_one_le_exp (L : ℝ)
        linarith
      have h6 : (4 : ℝ) ≤ Real.exp 2 := by
        have h7 : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp (1 : ℝ)
          linarith
        have h8 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        rw [h8]
        nlinarith
      have e : Real.exp (((m' : ℝ) + 2) * L) = Real.exp L ^ m' * Real.exp 2 ^ L := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
      rw [e]
      exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h5 _)
        (pow_le_pow_left₀ (by norm_num) h6 _) (by positivity) (by positivity)
    have e : 25 * Real.exp ((2 * (m' : ℝ) + 4) * L)
        = (5 * Real.exp (((m' : ℝ) + 2) * L)) * (5 * Real.exp (((m' : ℝ) + 2) * L)) := by
      rw [mul_mul_mul_comm, ← Real.exp_add]
      congr 1
      · norm_num
      · congr 1; ring
    rw [h1, e, Nat.cast_mul]
    exact mul_le_mul h3 h3 (Nat.cast_nonneg _) (by positivity)
  refine (measure_mono_ae hincl).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hone : ∀ k ∈ Mesh, P (⋃ n, {ω | s ≤ T k n ω})
      ≤ ENNReal.ofReal (Real.exp (M0 * ((L : ℝ) + 1 + Cb) - s / 2)) := by
    intro k _
    rw [(hTmono k).measure_iUnion]
    exact iSup_le fun n => hline k n
  refine (Finset.sum_le_sum hone).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (mul_le_mul_of_nonneg_right hcardM (Real.exp_pos _).le).trans (le_of_eq ?_)
  have es : s / 2 = (2 * (m' : ℝ) + 5 + M0) * L := by
    rw [hs, hC1]
    field_simp
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, es]
  congr 2
  ring

end ArwHyper.RunningMaxima
