/-
`FreshSigns`: if the squares of the terms have a sum of finite mean, then the sums converge
almost surely and in `L^2`, to a limit with mean `0` whose second moment is that mean.
-/
import ArwInterface.ReadMartProof

open MeasureTheory ProbabilityTheory LatticeProb Filter
open scoped ENNReal Topology

namespace ArwInterface

namespace Reading

variable {ι α : Type} [Countable ι] [DecidableEq ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {idx : ℕ → (ι → α) → ι} {h : α → ℝ} {w : ℕ → (ι → α) → ℝ}
  {ν : Measure α} [IsProbabilityMeasure ν]

/-- A bounded weight of the past is orthogonal to the value read next. -/
theorem integral_mul_value (hidx : IsExploration (X := fun _ => α) idx)
    (hb : ∀ a, |h a| ≤ 1) (h0 : ∫ a, h a ∂ν = 0) {t : ℕ} {Y : (ι → α) → ℝ}
    (hY : Measurable[readFiltration idx hidx t] Y) {C : ℝ} (hC : ∀ ω, |Y ω| ≤ C) :
    ∫ ω, Y ω * h (ω (idx t ω)) ∂Measure.infinitePi (fun _ : ι => ν) = 0 := by
  have hYm : Measurable Y := hY.mono ((readFiltration idx hidx).le t) le_rfl
  have hint : Integrable (fun ω => Y ω * h (ω (idx t ω))) (Measure.infinitePi fun _ : ι => ν) :=
    integrable_bdd (hYm.mul (measurable_value_pi hidx t)) fun ω => abs_term_le hb (hC ω) _
  have h1 := condExp_mul_of_stronglyMeasurable_left (m := readFiltration idx hidx t)
    (μ := Measure.infinitePi fun _ : ι => ν) (f := Y) (g := fun ω => h (ω (idx t ω)))
    hY.stronglyMeasurable hint (integrable_value hidx hb t)
  rw [← integral_condExp ((readFiltration idx hidx).le t)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h1, condExp_value (ν := ν) hidx hb h0 t] with ω a1 a2
  change ((Measure.infinitePi fun _ : ι => ν)[Y * fun ω => h (ω (idx t ω)) |
    readFiltration idx hidx t]) ω = 0
  rw [a1, Pi.mul_apply, a2, mul_zero]

omit [Countable ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable α]
  [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem abs_readSum_le (hb : ∀ a, |h a| ≤ 1) {B : ℝ} (hB : ∀ t ω, |w t ω| ≤ B) (N : ℕ)
    (ω : ι → α) : |readSum idx h w N ω| ≤ N * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun t _ => abs_term_le hb (hB t ω) _).trans ?_
  simp

theorem integral_readSum (hidx : IsExploration (X := fun _ => α) idx)
    (hro : ReadsOnlyRevealed (X := fun _ => α) idx) (hb : ∀ a, |h a| ≤ 1)
    (h0 : ∫ a, h a ∂ν = 0) (hwm : ∀ t, Measurable (w t)) {B : ℝ} (hB : ∀ t ω, |w t ω| ≤ B)
    (hpred : Predictable idx w) (N : ℕ) :
    ∫ ω, readSum idx h w N ω ∂Measure.infinitePi (fun _ : ι => ν) = 0 := by
  unfold readSum
  rw [integral_finsetSum]
  · exact Finset.sum_eq_zero fun t _ =>
      integral_mul_value hidx hb h0 (measurable_weight hidx hro hpred t) (hB t)
  · exact fun t _ => integrable_bdd ((hwm t).mul (measurable_value_pi hidx t))
      fun ω => abs_term_le hb (hB t ω) _

/-- The increments are orthogonal. -/
theorem integral_sq_sub (hidx : IsExploration (X := fun _ => α) idx)
    (hro : ReadsOnlyRevealed (X := fun _ => α) idx) (hb : ∀ a, |h a| ≤ 1)
    (h0 : ∫ a, h a ∂ν = 0) (hwm : ∀ t, Measurable (w t)) {B : ℝ} (hB : ∀ t ω, |w t ω| ≤ B)
    (hpred : Predictable idx w) {M N : ℕ} (hMN : M ≤ N) :
    ∫ ω, (readSum idx h w N ω - readSum idx h w M ω) ^ 2 ∂Measure.infinitePi (fun _ : ι => ν)
      = ∑ t ∈ Finset.Ico M N,
          ∫ ω, (w t ω * h (ω (idx t ω))) ^ 2 ∂Measure.infinitePi (fun _ : ι => ν) := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ N hMN ih =>
    set P := Measure.infinitePi fun _ : ι => ν with hP
    have hsm : ∀ n, Measurable (readSum idx h w n) := fun n =>
      (measurable_readSum hidx hro hpred n).mono ((readFiltration idx hidx).le n) le_rfl
    have hDm : Measurable fun ω => readSum idx h w N ω - readSum idx h w M ω :=
      (hsm N).sub (hsm M)
    have hDb : ∀ ω, |readSum idx h w N ω - readSum idx h w M ω| ≤ N * B + M * B := fun ω =>
      (abs_sub _ _).trans
        (add_le_add (abs_readSum_le hb hB N ω) (abs_readSum_le hb hB M ω))
    have htm : Measurable fun ω => w N ω * h (ω (idx N ω)) :=
      (hwm N).mul (measurable_value_pi hidx N)
    have htb : ∀ ω, |w N ω * h (ω (idx N ω))| ≤ B := fun ω => abs_term_le hb (hB N ω) _
    have hYb : ∀ ω, |(readSum idx h w N ω - readSum idx h w M ω) * w N ω|
        ≤ (N * B + M * B) * B := by
      intro ω
      rw [abs_mul]
      exact mul_le_mul (hDb ω) (hB N ω) (abs_nonneg _) ((abs_nonneg _).trans (hDb ω))
    have hY : Measurable[readFiltration idx hidx N]
        fun ω => (readSum idx h w N ω - readSum idx h w M ω) * w N ω :=
      ((measurable_readSum hidx hro hpred N).sub
        ((measurable_readSum hidx hro hpred M).mono ((readFiltration idx hidx).mono hMN)
          le_rfl)).mul (measurable_weight hidx hro hpred N)
    have hcross := integral_mul_value (ν := ν) hidx hb h0 hY hYb
    have i1 : Integrable (fun ω => (readSum idx h w N ω - readSum idx h w M ω) ^ 2) P :=
      integrable_bdd (hDm.pow_const 2) (C := (N * B + M * B) ^ 2) fun ω => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hDb ω) 2
    have i2 : Integrable (fun ω =>
        (readSum idx h w N ω - readSum idx h w M ω) * w N ω * h (ω (idx N ω))) P :=
      integrable_bdd ((hY.mono ((readFiltration idx hidx).le N) le_rfl).mul
          (measurable_value_pi hidx N))
        fun ω => abs_term_le hb (hYb ω) _
    have i3 : Integrable (fun ω => (w N ω * h (ω (idx N ω))) ^ 2) P :=
      integrable_bdd (htm.pow_const 2) (C := B ^ 2) fun ω => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (htb ω) 2
    have e : (fun ω => (readSum idx h w (N + 1) ω - readSum idx h w M ω) ^ 2)
        = fun ω => (readSum idx h w N ω - readSum idx h w M ω) ^ 2
          + 2 * ((readSum idx h w N ω - readSum idx h w M ω) * w N ω * h (ω (idx N ω)))
          + (w N ω * h (ω (idx N ω))) ^ 2 := by
      funext ω
      have : readSum idx h w (N + 1) ω = readSum idx h w N ω + w N ω * h (ω (idx N ω)) :=
        Finset.sum_range_succ _ _
      rw [this]
      ring
    have i4 := i2.const_mul 2
    rw [Finset.sum_Ico_succ_top hMN, ← ih, e, integral_add (by exact i1.add i4) i3,
      integral_add i1 i4, integral_const_mul, hcross, mul_zero, add_zero]

/-- The mean of the square of the term number `t`. -/
noncomputable def termSq (ν : Measure α) (idx : ℕ → (ι → α) → ι) (h : α → ℝ)
    (w : ℕ → (ι → α) → ℝ) (t : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal ((w t ω * h (ω (idx t ω))) ^ 2) ∂Measure.infinitePi (fun _ : ι => ν)

omit [IsProbabilityMeasure ν] in
theorem lintegral_readSq (hidx : IsExploration (X := fun _ => α) idx)
    (hwm : ∀ t, Measurable (w t)) :
    ∫⁻ ω, readSq idx h w ω ∂Measure.infinitePi (fun _ : ι => ν)
      = ∑' t, termSq ν idx h w t :=
  lintegral_tsum fun t =>
    (((hwm t).mul (measurable_value_pi hidx t)).pow_const 2).ennreal_ofReal.aemeasurable

theorem eLpNorm_two_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f P) :
    eLpNorm f 2 P ^ 2 = ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂P := by
  have := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf
  rw [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] at this
  rw [this]
  refine lintegral_congr fun ω => ?_
  rw [ENNReal.rpow_two, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

theorem eLpNorm_readSum_sub_sq (hidx : IsExploration (X := fun _ => α) idx)
    (hro : ReadsOnlyRevealed (X := fun _ => α) idx) (hb : ∀ a, |h a| ≤ 1)
    (h0 : ∫ a, h a ∂ν = 0) (hwm : ∀ t, Measurable (w t)) {B : ℝ} (hB : ∀ t ω, |w t ω| ≤ B)
    (hpred : Predictable idx w) {M N : ℕ} (hMN : M ≤ N) :
    eLpNorm (readSum idx h w N - readSum idx h w M) 2 (Measure.infinitePi fun _ : ι => ν) ^ 2
      = ∑ t ∈ Finset.Ico M N, termSq ν idx h w t := by
  have hsm : ∀ n, Measurable (readSum idx h w n) := fun n =>
    (measurable_readSum hidx hro hpred n).mono ((readFiltration idx hidx).le n) le_rfl
  have hDm : Measurable (readSum idx h w N - readSum idx h w M) := (hsm N).sub (hsm M)
  have hDb : ∀ ω, |readSum idx h w N ω - readSum idx h w M ω| ≤ N * B + M * B := fun ω =>
    (abs_sub _ _).trans (add_le_add (abs_readSum_le hb hB N ω) (abs_readSum_le hb hB M ω))
  have i1 : Integrable (fun ω => (readSum idx h w N ω - readSum idx h w M ω) ^ 2)
      (Measure.infinitePi fun _ : ι => ν) :=
    integrable_bdd (((hsm N).sub (hsm M)).pow_const 2) (C := (N * B + M * B) ^ 2) fun ω => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hDb ω) 2
  have i2 : ∀ t, Integrable (fun ω => (w t ω * h (ω (idx t ω))) ^ 2)
      (Measure.infinitePi fun _ : ι => ν) := fun t =>
    integrable_bdd (((hwm t).mul (measurable_value_pi hidx t)).pow_const 2) (C := B ^ 2)
      fun ω => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_term_le hb (hB t ω) _) 2
  rw [eLpNorm_two_sq hDm.aestronglyMeasurable]
  simp only [Pi.sub_apply]
  rw [← ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun ω => sq_nonneg _),
    integral_sq_sub hidx hro hb h0 hwm hB hpred hMN,
    ENNReal.ofReal_sum_of_nonneg fun t _ => integral_nonneg fun ω => sq_nonneg _]
  exact Finset.sum_congr rfl fun t _ =>
    ofReal_integral_eq_lintegral_ofReal (i2 t) (ae_of_all _ fun ω => sq_nonneg _)

theorem le_rpow_half_of_sq_le {x y : ℝ≥0∞} (hxy : x ^ 2 ≤ y) : x ≤ y ^ (2⁻¹ : ℝ) := by
  rw [ENNReal.le_rpow_inv_iff two_pos, ENNReal.rpow_two]
  exact hxy

end Reading

open Reading

theorem FreshSigns_holds : FreshSigns := by
  intro ι α _ _ _ _ _ _ _ ν _ h hb h0 idx hidx hro w hwm hwb hpred hfin
  obtain ⟨B, hB⟩ := hwb
  set P := Measure.infinitePi fun _ : ι => ν with hP
  set Z := readSum idx h w with hZ
  set ℱ := readFiltration idx hidx with hℱ
  have hmart : Martingale Z ℱ P := martingale_readSum hidx hro hb h0 hwm hB hpred
  have hZm : ∀ N, AEStronglyMeasurable (Z N) P := fun N =>
    ((hmart.stronglyMeasurable N).mono (ℱ.le N)).aestronglyMeasurable
  have hK : ∫⁻ ω, readSq idx h w ω ∂P = ∑' t, termSq ν idx h w t := lintegral_readSq hidx hwm
  rw [hK] at hfin
  have hsub : ∀ M N, M ≤ N →
      eLpNorm (Z N - Z M) 2 P ^ 2 = ∑ t ∈ Finset.Ico M N, termSq ν idx h w t := fun M N hMN =>
    eLpNorm_readSum_sub_sq hidx hro hb h0 hwm hB hpred hMN
  have hZ0 : Z 0 = 0 := by
    funext ω
    simp [hZ, readSum]
  have hsq : ∀ N, eLpNorm (Z N) 2 P ^ 2 = ∑ t ∈ Finset.range N, termSq ν idx h w t := by
    intro N
    have := hsub 0 N (Nat.zero_le _)
    rwa [hZ0, sub_zero, ← Finset.range_eq_Ico] at this
  set R : ℝ≥0∞ := (∑' t, termSq ν idx h w t) ^ (2⁻¹ : ℝ) with hR
  have hRtop : R ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin
  have h2 : ∀ N, eLpNorm (Z N) 2 P ≤ (R.toNNReal : ℝ≥0∞) := by
    intro N
    rw [ENNReal.coe_toNNReal hRtop]
    refine le_rpow_half_of_sq_le ?_
    rw [hsq N]
    exact ENNReal.sum_le_tsum _
  have h1 : ∀ N, eLpNorm (Z N) 1 P ≤ (R.toNNReal : ℝ≥0∞) := fun N =>
    (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans (h2 N)
  set S := ℱ.limitProcess Z P with hS
  have hae : ∀ᵐ ω ∂P, Tendsto (fun N => Z N ω) atTop (𝓝 (S ω)) :=
    hmart.submartingale.ae_tendsto_limitProcess h1
  have hS2 : MemLp S 2 P := hmart.submartingale.memLp_limitProcess h2
  have hSm : AEStronglyMeasurable S P := hS2.aestronglyMeasurable
  have htail : ∀ N, eLpNorm (Z N - S) 2 P
      ≤ (∑' k, termSq ν idx h w (k + N)) ^ (2⁻¹ : ℝ) := by
    intro N
    rw [eLpNorm_sub_comm]
    refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := fun M => Z M - Z N) ?_
      (fun M => (hZm M).sub (hZm N)) (hSm.sub (hZm N)) ?_
    · filter_upwards [eventually_ge_atTop N] with M hM
      refine le_rpow_half_of_sq_le ?_
      rw [hsub N M hM, Finset.sum_Ico_eq_sum_range]
      simp only [add_comm N]
      exact ENNReal.sum_le_tsum _
    · filter_upwards [hae] with ω hω
      exact hω.sub_const (Z N ω)
  have hL2 : Tendsto (fun N => eLpNorm (Z N - S) 2 P) atTop (𝓝 0) := by
    have h3 := (ENNReal.tendsto_sum_nat_add (termSq ν idx h w) hfin).ennrpow_const (2⁻¹ : ℝ)
    rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] at h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => bot_le)
      htail
  have hZint : ∀ N, Integrable (Z N) P := fun N => hmart.integrable N
  have hmean : ∫ ω, S ω ∂P = 0 := by
    have hL1 : Tendsto (fun N => eLpNorm (Z N - S) 1 P) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL2 (fun _ => bot_le)
        fun _ => eLpNorm_le_eLpNorm_of_exponent_le one_le_two
    have h3 := tendsto_integral_of_L1' (μ := P) S (F := Z) (l := atTop)
      (Eventually.of_forall hZint) hL1
    have h4 : (fun N => ∫ ω, Z N ω ∂P) = fun _ => 0 := by
      funext N
      exact integral_readSum hidx hro hb h0 hwm hB hpred N
    rw [h4] at h3
    exact tendsto_nhds_unique h3 tendsto_const_nhds
  have hnorm : Tendsto (fun N => eLpNorm (Z N) 2 P) atTop (𝓝 (eLpNorm S 2 P)) := by
    have hfinS : eLpNorm S 2 P ≠ ⊤ := hS2.eLpNorm_ne_top
    have hlow : Tendsto (fun N => eLpNorm S 2 P - eLpNorm (Z N - S) 2 P) atTop
        (𝓝 (eLpNorm S 2 P)) := by
      have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := eLpNorm S 2 P)) hL2 (Or.inl hfinS)
      rwa [tsub_zero] at this
    have hup : Tendsto (fun N => eLpNorm S 2 P + eLpNorm (Z N - S) 2 P) atTop
        (𝓝 (eLpNorm S 2 P)) := by
      have := (tendsto_const_nhds (x := eLpNorm S 2 P)).add hL2
      rwa [add_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun N => ?_) fun N => ?_
    · refine tsub_le_iff_right.mpr ?_
      have := eLpNorm_add_le (μ := P) (f := Z N) (g := S - Z N) (p := 2) one_le_two
      rwa [add_sub_cancel, eLpNorm_sub_comm S] at this
    · have := eLpNorm_add_le (μ := P) (f := S) (g := Z N - S) (p := 2) one_le_two
      rwa [add_sub_cancel] at this
  have hsecond : eLpNorm S 2 P ^ 2 = ∑' t, termSq ν idx h w t := by
    have h3 := ENNReal.Tendsto.pow (n := 2) hnorm
    simp only [hsq] at h3
    exact tendsto_nhds_unique h3 (ENNReal.tendsto_nat_tsum _)
  refine ⟨S, hS2, hae, hL2, hmean, ?_⟩
  rw [hK, ← eLpNorm_two_sq hSm, hsecond]

end ArwInterface
