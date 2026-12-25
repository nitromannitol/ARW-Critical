import StoredChipsShape.KilledGreenSubsequences

/-!
# The limit in `L¹` (S l.376)

The limits found in `KilledGreenSubsequences.lean` vanish off the cube, are integrable and are
limits in `L¹`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology BoundedContinuousFunction
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred Concentration)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

variable {d J : ℕ}

lemma greenLimit_nontriv [NeZero d] : Nontrivial (Pt d) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, fun h => ?_⟩⟩
  have := congrArg (fun x : Pt d => x ⟨0, hd⟩) h
  simp at this

lemma greenLimit_bigCube_open : IsOpen (bigCube d J) := by
  have h : bigCube d J
      = ⋂ i : Fin d, (fun x : Pt d => x i) ⁻¹' Set.Ioo (-(J : ℝ)) (-(J : ℝ) + 2 * J) := by
    ext x
    simp [bigCube, openCube]
  rw [h]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i)

lemma greenLimit_mem_bigCube {x : Pt d} : x ∈ bigCube d J ↔ ∀ i, |x i| < (J : ℝ) := by
  show (∀ i, -(J : ℝ) < x i ∧ x i < -(J : ℝ) + 2 * J) ↔ _
  refine forall_congr' fun i => ?_
  rw [abs_lt]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by linarith⟩

lemma greenLimit_cube_norm (A : ℝ) {x : Pt d} (hx : ∀ i, |x i| ≤ A) :
    ‖x‖ ≤ Real.sqrt (d * A ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun i _ => ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
  rw [Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2

lemma greenLimit_bigCube_bounded : Bornology.IsBounded (bigCube d J) :=
  (Metric.isBounded_closedBall (x := (0 : Pt d)) (r := Real.sqrt (d * (J : ℝ) ^ 2))).subset
    fun _ hx => mem_closedBall_zero_iff.2
      (greenLimit_cube_norm _ fun i => (greenLimit_mem_bigCube.1 hx i).le)

/-- The Laplacian of a test function is continuous, with compact support in the support. -/
lemma greenLimit_lap_facts {φ : Pt d → ℝ}
    (h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (h2 : HasCompactSupport φ) :
    Continuous (Laplacian.laplacian φ) ∧ HasCompactSupport (Laplacian.laplacian φ) ∧
      ∀ x ∉ tsupport φ, Laplacian.laplacian φ x = 0 := by
  have h0 : ∀ x ∉ tsupport φ, Laplacian.laplacian φ x = 0 := fun x hx => by
    rw [notMem_tsupport_iff_eventuallyEq] at hx
    rw [(InnerProductSpace.laplacian_congr_nhds hx).eq_of_nhds,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    simp
  have hsub : tsupport (Laplacian.laplacian φ) ⊆ tsupport φ :=
    closure_minimal (fun x hx => by_contra fun h => hx (h0 x h)) (isClosed_tsupport _)
  refine ⟨?_, h2.of_isClosed_subset (isClosed_tsupport _) hsub, h0⟩
  have h3 : ContDiff ℝ 2 φ := h1.of_le (WithTop.coe_le_coe.2 le_top)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  exact continuous_finsetSum _ fun i _ =>
    (continuous_eval_const _).comp (h3.continuous_iteratedFDeriv le_rfl)

lemma greenLimit_mem_box' {n : ℕ} {z : Site d} :
    z ∈ killBox d J n ↔ ∀ i, -(⌈(J : ℝ) * scale d n⌉₊ : ℤ) < z i ∧
      z i < (⌈(J : ℝ) * scale d n⌉₊ : ℤ) := by
  simp [killBox, StoredChips.centred, Fintype.mem_piFinset]

lemma greenLimit_green_zero {n : ℕ} {z : Site d} (hz : z ∉ killBox d J n) :
    greenS d J n z = 0 := by
  unfold greenS greenAt
  rw [dite_eq_right (fun h => hz h.2), mul_zero]

lemma greenLimit_green_step [NeZero d] (h0a : CellsAndLaplacian) {n : ℕ} (hn : 1 ≤ n) :
    Measurable (scaledGreen d J n) ∧ Integrable (scaledGreen d J n) :=
  greenLimit_step h0a hn (greenS d J n) fun _ hz => greenLimit_green_zero hz

/-- `S_R` vanishes away from the cube. -/
lemma greenLimit_far [NeZero d] {n : ℕ} (hn : 1 ≤ n) {y : Pt d} (hy : ∃ i, (J : ℝ) + 2 < |y i|) :
    scaledGreen d J n y = 0 := by
  obtain ⟨i, hi⟩ := hy
  have hR : 1 ≤ scale d n := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  refine greenLimit_green_zero fun hx => ?_
  obtain ⟨hlo, hhi⟩ := greenLimit_mem_box'.1 hx i
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hm2 := Nat.ceil_lt_add_one (show 0 ≤ (J : ℝ) * scale d n
    from mul_nonneg (Nat.cast_nonneg _) (by linarith))
  have hfl : (cellOf (scale d n) y i : ℝ) ≤ scale d n * y i := Int.floor_le _
  have hfl' : scale d n * y i < (cellOf (scale d n) y i : ℝ) + 1 := Int.lt_floor_add_one _
  have h1 : (cellOf (scale d n) y i : ℝ) < (⌈(J : ℝ) * scale d n⌉₊ : ℝ) := by exact_mod_cast hhi
  have h2 : -(⌈(J : ℝ) * scale d n⌉₊ : ℝ) < (cellOf (scale d n) y i : ℝ) := by
    exact_mod_cast hlo
  rcases lt_abs.1 hi with h | h
  · have := mul_le_mul_of_nonneg_left h.le (show 0 ≤ scale d n by linarith)
    nlinarith
  · have := mul_le_mul_of_nonneg_left (show y i ≤ -((J : ℝ) + 2) by linarith)
      (show 0 ≤ scale d n by linarith)
    have h3 : -(⌈(J : ℝ) * scale d n⌉₊ : ℤ) + 1 ≤ cellOf (scale d n) y i := by omega
    have h4 : -(⌈(J : ℝ) * scale d n⌉₊ : ℝ) + 1 ≤ (cellOf (scale d n) y i : ℝ) := by
      exact_mod_cast h3
    nlinarith

/-- A limit off the origin is `0` off the cube, integrable, and the limit in `L¹`. -/
lemma greenLimit_l1 [NeZero d] (h3a : KilledGreenBounds) (h3b : KilledGreenRegularity)
    (h0 : KilledWalkGreenBounds) (h0a : CellsAndLaplacian) (hd : 2 ≤ d)
    (hJ : 1 ≤ J) (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop) (S : Pt d → ℝ)
    (hS : ContinuousOn S {0}ᶜ)
    (hpt : ∀ x : Pt d, x ≠ 0 → Tendsto (fun k => scaledGreen d J (σ k) x) atTop (𝓝 (S x)))
    (hlu : TendstoLocallyUniformlyOn (fun k => scaledGreen d J (σ k)) S atTop {0}ᶜ) :
    (∀ x ∉ bigCube d J, S x = 0) ∧ Integrable S ∧
      Tendsto (fun k => ∫⁻ x, ENNReal.ofReal |scaledGreen d J (σ k) x - S x|) atTop (𝓝 0) := by
  have := greenLimit_nontriv (d := d)
  have h0ae : ∀ᵐ x : Pt d, x ≠ 0 := by simp [ae_iff]
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hout : ∀ x ∉ bigCube d J, S x = 0 := by
    intro x hx
    rw [greenLimit_mem_bigCube] at hx
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hi
      omega
    obtain ⟨C, -, hface⟩ := greenLimit_face h3b hd hJ
    have ht : Tendsto (fun k => C / scale d (σ k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (greenLimit_scale.comp hσ)
    refine le_antisymm (le_of_tendsto_of_tendsto (hpt x hx0) ht ?_)
      (ge_of_tendsto' (hpt x hx0) fun k => greenLimit_nonneg h0 _ _)
    filter_upwards [hσ.eventually hface] with k hk using hk x ⟨i, hi⟩
  have hSm : AEStronglyMeasurable S volume := by
    have := hS.aestronglyMeasurable (μ := volume) (measurableSet_singleton _).compl
    rwa [restrict_compl_singleton] at this
  have hS0 : ∀ x : Pt d, x ≠ 0 → 0 ≤ S x := fun x hx =>
    ge_of_tendsto' (hpt x hx) fun k => greenLimit_nonneg h0 _ _
  have hL : Tendsto (fun k => ∫⁻ x, ENNReal.ofReal |scaledGreen d J (σ k) x - S x|)
      atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    by_cases htop : ε = ⊤
    · exact Eventually.of_forall fun k => htop ▸ le_top
    obtain ⟨e, he, rfl⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e = ε :=
      ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, ENNReal.ofReal_toReal htop⟩
    obtain ⟨C, hC, -, hball⟩ := h3a d hd J hJ
    set b : ℝ := min (1 / 2) (e / (4 * C)) with hbdef
    have hb0 : 0 < b := lt_min (by norm_num) (by positivity)
    have hb1 : b < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hbb : C * b ^ 2 * (1 + |Real.log b|) ≤ e / 4 := by
      have h1 : 1 + |Real.log b| ≤ b⁻¹ := by
        rw [abs_of_nonpos (Real.log_nonpos hb0.le hb1.le), ← Real.log_inv]
        linarith [Real.log_le_sub_one_of_pos (inv_pos.2 hb0)]
      have h2 : C * b ≤ e / 4 := by
        have := mul_le_mul_of_nonneg_left (min_le_right (1 / 2) (e / (4 * C))) hC.le
        rw [← hbdef] at this
        refine this.trans_eq ?_
        field_simp
      calc C * b ^ 2 * (1 + |Real.log b|) ≤ C * b ^ 2 * b⁻¹ :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = C * b := by field_simp
        _ ≤ e / 4 := h2
    have hsmall : ∀ᶠ k in atTop, ∫⁻ x in Metric.closedBall (0 : Pt d) b,
        ENNReal.ofReal (scaledGreen d J (σ k) x) ≤ ENNReal.ofReal (e / 3) := by
      have h := eventually_lt_of_limsup_lt (lt_of_le_of_lt (hball b hb0 hb1)
        ((ENNReal.ofReal_lt_ofReal_iff (show 0 < e / 3 by positivity)).2 (by linarith)))
      filter_upwards [hσ.eventually h] with k hk using hk.le
    have hev1 : ∀ᶠ k in atTop, 1 ≤ σ k := hσ.eventually_ge_atTop 1
    have hfatou : ∫⁻ x in Metric.closedBall (0 : Pt d) b, ENNReal.ofReal (S x)
        ≤ ENNReal.ofReal (e / 3) := by
      obtain ⟨k0, hk0⟩ := eventually_atTop.1 hev1
      have hm : ∀ k, Measurable fun x =>
          ENNReal.ofReal (scaledGreen d J (σ (k + k0)) x) := fun k =>
        (greenLimit_green_step h0a (hk0 _ (Nat.le_add_left _ _))).1.ennreal_ofReal
      have hae : ∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : Pt d) b),
          ENNReal.ofReal (S x) = liminf (fun k =>
            ENNReal.ofReal (scaledGreen d J (σ (k + k0)) x)) atTop := by
        filter_upwards [ae_restrict_of_ae h0ae] with x hx
        exact ((ENNReal.tendsto_ofReal ((hpt x hx).comp
          (tendsto_add_atTop_nat k0))).liminf_eq).symm
      rw [lintegral_congr_ae hae]
      refine (lintegral_liminf_le hm).trans (liminf_le_of_frequently_le' ?_)
      exact ((tendsto_add_atTop_nat k0).eventually hsmall).frequently
    set T : ℝ := Real.sqrt (d * ((J : ℝ) + 2) ^ 2) with hT
    set A : Set (Pt d) := Metric.closedBall 0 T \ Metric.ball 0 b with hA
    have hAc : IsCompact A := (isCompact_closedBall _ _).diff Metric.isOpen_ball
    have hAm : MeasurableSet A := measurableSet_closedBall.diff measurableSet_ball
    have hA0 : A ⊆ {0}ᶜ := by
      intro x hx h
      rw [Set.mem_singleton_iff] at h
      exact hx.2 (h ▸ Metric.mem_ball_self hb0)
    set v : ℝ := (volume A).toReal with hv
    have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
    set δ : ℝ := e / (3 * (v + 1)) with hδdef
    have hδ : 0 < δ := by positivity
    have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_compl_singleton).1 hlu A
      hA0 hAc
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu δ hδ, hsmall, hev1] with k h1 h2 h3
    have hpw : ∀ᵐ x : Pt d, ENNReal.ofReal |scaledGreen d J (σ k) x - S x|
        ≤ (Metric.closedBall (0 : Pt d) b).indicator (fun x =>
            ENNReal.ofReal (scaledGreen d J (σ k) x) + ENNReal.ofReal (S x)) x
          + A.indicator (fun _ => ENNReal.ofReal δ) x := by
      filter_upwards [h0ae] with x hx
      have a0 := greenLimit_nonneg h0 (J := J) (σ k) x
      have b0 := hS0 x hx
      by_cases hxb : x ∈ Metric.closedBall (0 : Pt d) b
      · rw [Set.indicator_of_mem hxb, ← ENNReal.ofReal_add a0 b0]
        refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      by_cases hxT : x ∈ Metric.closedBall (0 : Pt d) T
      · have hxA : x ∈ A := ⟨hxT, fun h => hxb (Metric.ball_subset_closedBall h)⟩
        rw [Set.indicator_of_mem hxA]
        refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
        have := h1 x hxA
        rw [Real.dist_eq, abs_sub_comm] at this
        exact this.le
      have hfar : ∃ i, (J : ℝ) + 2 < |x i| := by
        by_contra h
        push Not at h
        exact hxT (mem_closedBall_zero_iff.2 (greenLimit_cube_norm _ h))
      have hxc : x ∉ bigCube d J := fun h => by
        obtain ⟨i, hi⟩ := hfar
        linarith [greenLimit_mem_bigCube.1 h i]
      rw [greenLimit_far h3 hfar, hout x hxc, sub_zero, abs_zero, ENNReal.ofReal_zero]
      exact bot_le
    refine (lintegral_mono_ae hpw).trans ?_
    rw [lintegral_add_right _ (measurable_const.indicator hAm),
      lintegral_indicator measurableSet_closedBall, lintegral_indicator_const hAm,
      lintegral_add_left (greenLimit_green_step h0a h3).1.ennreal_ofReal]
    have h4 : ENNReal.ofReal δ * volume A ≤ ENNReal.ofReal (e / 3) := by
      rw [← ENNReal.ofReal_toReal hAc.measure_lt_top.ne, ← hv, ← ENNReal.ofReal_mul hδ.le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hδdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    refine (add_le_add (add_le_add h2 hfatou) h4).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  refine ⟨hout, ?_, hL⟩
  obtain ⟨k, hk1, hk2⟩ := ((hL.eventually (Iio_mem_nhds zero_lt_one)).and
    (hσ.eventually_ge_atTop 1)).exists
  have hi := (greenLimit_green_step (d := d) (J := J) h0a hk2).2
  have hdiff : Integrable (fun x => scaledGreen d J (σ k) x - S x) := by
    refine ⟨hi.aestronglyMeasurable.sub hSm, (hasFiniteIntegral_iff_norm _).2 ?_⟩
    simp only [Real.norm_eq_abs]
    exact lt_trans hk1 ENNReal.one_lt_top
  exact (hi.sub hdiff).congr (Eventually.of_forall fun x => by simp)

end HeightStacks.Shape
