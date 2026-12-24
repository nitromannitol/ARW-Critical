-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
M03, the limit measures (l.521-522): the integrals against a continuous compactly
supported test are martingales (M01), bounded in `L²` by the energy bound (M02).
They converge almost surely and in `L²`; a countable family of tests gives the
limit for all tests at once, and the Riesz representation gives the measure.
-/
import D4.Pieces.Scales
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Measure.GiryMonad

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap CompactlySupported

namespace D4

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The measure at a finite step is finite on compact sets. -/
theorem M03_limit_finiteOnCompacts {χ : ℝ → ℝ} {P : Measure Ω} {X : ℝ≥0 → E4 → Ω → ℝ}
    (hX : IsScaleField χ P X) (b k : ℕ) (ω : Ω) :
    IsFiniteMeasureOnCompacts (approxMeasure X b k ω) := by
  refine ⟨fun K hK => ?_⟩
  have hc : Continuous fun x : E4 => X k x ω :=
    (hX.continuous ω).comp (continuous_const.prodMk continuous_id)
  have hg : Continuous fun x : E4 =>
      ((b : ℝ) + 2 * k - X k x ω) * Real.exp (2 * X k x ω - 2 * k) :=
    (continuous_const.sub hc).mul
      (Real.continuous_exp.comp ((continuous_const.mul hc).sub continuous_const))
  unfold approxMeasure
  rw [withDensity_apply _ hK.measurableSet]
  refine lt_of_le_of_lt (lintegral_mono fun x => Set.indicator_le_self _ _ x) ?_
  exact (hg.continuousOn.integrableOn_compact hK).setLIntegral_lt_top

/-- A martingale bounded in `L²` converges almost surely and in `L²`. -/
theorem M03_limit_martingale {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ P) (hL : ∀ k, MemLp (M k) 2 P) {C : ℝ}
    (hC : ∀ k, ∫ ω, M k ω ^ 2 ∂P ≤ C) :
    ∃ Y : Ω → ℝ, MemLp Y 2 P ∧ (∀ᵐ ω ∂P, Tendsto (fun k => M k ω) atTop (𝓝 (Y ω))) ∧
      Tendsto (fun k => eLpNorm (fun ω => M k ω - Y ω) 2 P) atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := le_trans (integral_nonneg fun ω => sq_nonneg _) (hC 0)
  have hsqn : ∀ f : Ω → ℝ, MemLp f 2 P →
      eLpNorm f 2 P = ENNReal.ofReal ((∫ ω, f ω ^ 2 ∂P) ^ (2 : ℝ)⁻¹) := by
    intro f hf
    rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    norm_num [Real.norm_eq_abs, sq_abs]
  have hbdd : ∀ k, eLpNorm (M k) 2 P ≤ ((Real.toNNReal (C ^ (2 : ℝ)⁻¹) : ℝ≥0) : ℝ≥0∞) := by
    intro k
    rw [hsqn _ (hL k)]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (integral_nonneg fun ω => sq_nonneg _) (hC k) (by norm_num))
  have hsub : Submartingale M ℱ P := hM.submartingale
  have hbdd1 : ∀ k, eLpNorm (M k) 1 P ≤ ((Real.toNNReal (C ^ (2 : ℝ)⁻¹) : ℝ≥0) : ℝ≥0∞) :=
    fun k => (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans (hbdd k)
  set Y := ℱ.limitProcess M P with hY
  have hae : ∀ᵐ ω ∂P, Tendsto (fun k => M k ω) atTop (𝓝 (Y ω)) :=
    hsub.ae_tendsto_limitProcess hbdd1
  have hYL : MemLp Y 2 P := hsub.memLp_limitProcess hbdd
  set a : ℕ → ℝ := fun k => ∫ ω, M k ω ^ 2 ∂P with ha
  have horth : ∀ m n, m ≤ n → ∫ ω, (M n ω - M m ω) ^ 2 ∂P = a n - a m := by
    intro m n hmn
    have hprod : Integrable (M m * M n) P := (hL m).integrable_mul (hL n)
    have hcross : ∫ ω, M m ω * M n ω ∂P = a m := by
      have h1 : P[M m * M n|ℱ m] =ᵐ[P] M m * P[M n|ℱ m] :=
        condExp_mul_of_stronglyMeasurable_left (hM.stronglyAdapted m) hprod
          ((hL n).integrable one_le_two)
      have h2 : P[M m * M n|ℱ m] =ᵐ[P] fun ω => M m ω ^ 2 := by
        filter_upwards [h1, hM.condExp_ae_eq hmn] with ω e1 e2
        rw [e1, Pi.mul_apply, e2, sq]
      have h3 := integral_condExp (μ := P) (f := M m * M n) (ℱ.le m)
      rw [integral_congr_ae h2] at h3
      exact h3.symm
    have he : (fun ω => (M n ω - M m ω) ^ 2)
        = fun ω => M n ω ^ 2 - 2 * (M m ω * M n ω) + M m ω ^ 2 := by
      funext ω; ring
    have i1 : Integrable (fun ω => M n ω ^ 2) P := (hL n).integrable_sq
    have i2 : Integrable (fun ω => 2 * (M m ω * M n ω)) P := Integrable.const_mul hprod 2
    have i3 : Integrable (fun ω => M m ω ^ 2) P := (hL m).integrable_sq
    have i12 : Integrable (fun ω => M n ω ^ 2 - 2 * (M m ω * M n ω)) P := i1.sub i2
    rw [he, integral_add i12 i3, integral_sub i1 i2, integral_const_mul, hcross]
    simp only [ha]
    ring
  have hmono : Monotone a := by
    intro m n hmn
    have : 0 ≤ ∫ ω, (M n ω - M m ω) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
    rw [horth m n hmn] at this
    linarith
  have hba : BddAbove (Set.range a) := ⟨C, by rintro _ ⟨k, rfl⟩; exact hC k⟩
  have hlim : Tendsto a atTop (𝓝 (⨆ k, a k)) := tendsto_atTop_ciSup hmono hba
  have hbound : ∀ m, ∫⁻ ω, ENNReal.ofReal ((M m ω - Y ω) ^ 2) ∂P
      ≤ ENNReal.ofReal ((⨆ k, a k) - a m) := by
    intro m
    have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal ((M m ω - Y ω) ^ 2)
        = liminf (fun n => ENNReal.ofReal ((M n ω - M m ω) ^ 2)) atTop := by
      filter_upwards [hae] with ω hω
      have : Tendsto (fun n => ENNReal.ofReal ((M n ω - M m ω) ^ 2)) atTop
          (𝓝 (ENNReal.ofReal ((Y ω - M m ω) ^ 2))) :=
        ENNReal.tendsto_ofReal ((hω.sub_const _).pow 2)
      rw [this.liminf_eq, sub_sq_comm]
    rw [lintegral_congr_ae hpt]
    refine le_trans (lintegral_liminf_le' fun n => ?_) ?_
    · exact (((hL n).aestronglyMeasurable.sub (hL m).aestronglyMeasurable).aemeasurable.pow_const
          2).ennreal_ofReal
    · refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
      filter_upwards [eventually_ge_atTop m] with n hn
      have i : Integrable (fun ω => (M n ω - M m ω) ^ 2) P := ((hL n).sub (hL m)).integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall fun ω => sq_nonneg _),
        horth m n hn]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_ciSup hba n])
  refine ⟨Y, hYL, hae, ?_⟩
  have h0 : Tendsto (fun m => ∫ ω, (M m ω - Y ω) ^ 2 ∂P) atTop (𝓝 0) := by
    refine squeeze_zero (fun m => integral_nonneg fun ω => sq_nonneg _)
      (g := fun m => (⨆ k, a k) - a m) (fun m => ?_) ?_
    · have i : Integrable (fun ω => (M m ω - Y ω) ^ 2) P := ((hL m).sub hYL).integrable_sq
      have h := hbound m
      rw [← ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall fun ω => sq_nonneg _)] at h
      exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (le_ciSup hba m))).1 h
    · simpa using hlim.const_sub (⨆ k, a k)
  have h1 : Tendsto (fun m => ENNReal.ofReal ((∫ ω, (M m ω - Y ω) ^ 2 ∂P) ^ (2 : ℝ)⁻¹))
      atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (h0.rpow_const (p := (2 : ℝ)⁻¹) (Or.inr (by norm_num)))
    rwa [Real.zero_rpow (by norm_num), ENNReal.ofReal_zero] at this
  refine h1.congr fun m => ?_
  exact (hsqn _ ((hL m).sub hYL)).symm

/-- The cutoff that is `1` on the ball of radius `n`. -/
noncomputable def M03_limit_cut (n : ℕ) : E4 → ℝ := fun x => max 0 (min 1 ((n : ℝ) + 1 - ‖x‖))

theorem M03_limit_cut_cont (n : ℕ) : Continuous (M03_limit_cut n) := by
  unfold M03_limit_cut
  fun_prop

theorem M03_limit_cut_nonneg (n : ℕ) (x : E4) : 0 ≤ M03_limit_cut n x := le_max_left _ _

theorem M03_limit_cut_le_one (n : ℕ) (x : E4) : M03_limit_cut n x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem M03_limit_cut_eq_one {n : ℕ} {x : E4} (h : ‖x‖ ≤ n) : M03_limit_cut n x = 1 := by
  unfold M03_limit_cut
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem M03_limit_cut_eq_zero {n : ℕ} {x : E4} (h : (n : ℝ) + 1 ≤ ‖x‖) :
    M03_limit_cut n x = 0 := by
  unfold M03_limit_cut
  exact max_eq_left (le_trans (min_le_right _ _) (by linarith))

theorem M03_limit_cut_supp (n : ℕ) : HasCompactSupport (M03_limit_cut n) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E4) ((n : ℝ) + 1)) fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  exact M03_limit_cut_eq_zero hx.le

/-- A compactly supported function lives in some ball of integer radius. -/
theorem M03_limit_radius {f : E4 → ℝ} (hf : HasCompactSupport f) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ x : E4, (n : ℝ) < ‖x‖ → f x = 0 := by
  obtain ⟨r, hr⟩ := hf.isCompact.isBounded.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_ge r
  refine ⟨n + 1, by omega, fun x hx => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
  have := hr h
  rw [Metric.mem_closedBall, dist_zero_right] at this
  push_cast at hx
  linarith

/-- A countable family of tests which approximates every test under a cutoff. -/
theorem M03_limit_family : ∃ g : ℕ → ℕ → E4 → ℝ,
    (∀ n m, Continuous (g n m) ∧ HasCompactSupport (g n m)) ∧
    ∀ f : E4 → ℝ, Continuous f → ∀ n : ℕ, (∀ x : E4, (n : ℝ) < ‖x‖ → f x = 0) →
      ∀ ε : ℝ, 0 < ε → ∃ m, ∀ x, |f x - g n m x| ≤ ε * M03_limit_cut n x := by
  have hcpt : ∀ n : ℕ, CompactSpace (Metric.closedBall (0 : E4) ((n : ℝ) + 1)) :=
    fun n => isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hne : ∀ n : ℕ, Nonempty C(Metric.closedBall (0 : E4) ((n : ℝ) + 1), ℝ) := fun n => ⟨0⟩
  have hext : ∀ n m : ℕ, ∃ G : C(E4, ℝ),
      G.restrict (Metric.closedBall (0 : E4) ((n : ℝ) + 1))
        = TopologicalSpace.denseSeq C(Metric.closedBall (0 : E4) ((n : ℝ) + 1), ℝ) m :=
    fun n m => ContinuousMap.exists_restrict_eq Metric.isClosed_closedBall _
  choose G hG using hext
  refine ⟨fun n m x => M03_limit_cut n x * G n m x, fun n m => ?_, fun f hf n hfn ε hε => ?_⟩
  · exact ⟨(M03_limit_cut_cont n).mul (G n m).continuous, (M03_limit_cut_supp n).mul_right⟩
  · let fK : C(Metric.closedBall (0 : E4) ((n : ℝ) + 1), ℝ) :=
      ⟨fun x => f x, hf.comp continuous_subtype_val⟩
    obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq
      C(Metric.closedBall (0 : E4) ((n : ℝ) + 1), ℝ)).exists_dist_lt fK hε
    refine ⟨m, fun x => ?_⟩
    have hfx : f x = M03_limit_cut n x * f x := by
      rcases le_or_gt ‖x‖ n with h | h
      · rw [M03_limit_cut_eq_one h, one_mul]
      · rw [hfn x h, mul_zero]
    rcases le_or_gt ‖x‖ ((n : ℝ) + 1) with h | h
    · have hx : x ∈ Metric.closedBall (0 : E4) ((n : ℝ) + 1) := by
        rwa [Metric.mem_closedBall, dist_zero_right]
      have hd : |f x - G n m x| ≤ ε := by
        have h1 := (ContinuousMap.dist_apply_le_dist (f := fK)
          (g := TopologicalSpace.denseSeq C(Metric.closedBall (0 : E4) ((n : ℝ) + 1), ℝ) m)
          ⟨x, hx⟩).trans hm.le
        rw [← hG n m, Real.dist_eq] at h1
        exact h1
      show |f x - M03_limit_cut n x * G n m x| ≤ ε * M03_limit_cut n x
      conv_lhs => rw [hfx]
      rw [← mul_sub, abs_mul, abs_of_nonneg (M03_limit_cut_nonneg n x), mul_comm ε]
      exact mul_le_mul_of_nonneg_left hd (M03_limit_cut_nonneg n x)
    · have h0 : M03_limit_cut n x = 0 := M03_limit_cut_eq_zero h.le
      have hf0 : f x = 0 := hfn x (by linarith)
      simp [h0, hf0]

/-- If the integrals of the cutoffs and of the family converge, those of every
compactly supported continuous function converge. -/
theorem M03_limit_allTests (μ : ℕ → Measure E4) (hμ : ∀ k, IsFiniteMeasureOnCompacts (μ k))
    (g : ℕ → ℕ → E4 → ℝ) (hg : ∀ n m, Continuous (g n m) ∧ HasCompactSupport (g n m))
    (happ : ∀ f : E4 → ℝ, Continuous f → ∀ n : ℕ, (∀ x : E4, (n : ℝ) < ‖x‖ → f x = 0) →
      ∀ ε : ℝ, 0 < ε → ∃ m, ∀ x, |f x - g n m x| ≤ ε * M03_limit_cut n x)
    (hcut : ∀ n, ∃ c, Tendsto (fun k => ∫ x, M03_limit_cut n x ∂μ k) atTop (𝓝 c))
    (hfam : ∀ n m, ∃ c, Tendsto (fun k => ∫ x, g n m x ∂μ k) atTop (𝓝 c))
    (f : E4 → ℝ) (hf : Continuous f) (hfs : HasCompactSupport f) :
    ∃ c, Tendsto (fun k => ∫ x, f x ∂μ k) atTop (𝓝 c) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
  obtain ⟨n, -, hn⟩ := M03_limit_radius hfs
  obtain ⟨c, hc⟩ := hcut n
  have hc0 : 0 ≤ c := ge_of_tendsto' hc fun k =>
    integral_nonneg fun x => M03_limit_cut_nonneg n x
  set δ : ℝ := ε / (4 * (c + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨m, hm⟩ := happ f hf n hn δ hδ0
  obtain ⟨d, hd⟩ := hfam n m
  have h1 : ∀ᶠ k in atTop, ∫ x, M03_limit_cut n x ∂μ k < c + 1 :=
    hc.eventually (Iio_mem_nhds (by linarith))
  have h2 : ∀ᶠ k in atTop, dist (∫ x, g n m x ∂μ k) d < ε / 4 :=
    (Metric.tendsto_nhds.1 hd) _ (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and h2)
  have key : ∀ k, N ≤ k → dist (∫ x, f x ∂μ k) d < ε / 2 := by
    intro k hk
    have := hμ k
    have i1 : Integrable f (μ k) := hf.integrable_of_hasCompactSupport hfs
    have i2 : Integrable (g n m) (μ k) := (hg n m).1.integrable_of_hasCompactSupport (hg n m).2
    have i3 : Integrable (M03_limit_cut n) (μ k) :=
      (M03_limit_cut_cont n).integrable_of_hasCompactSupport (M03_limit_cut_supp n)
    have h3 : dist (∫ x, f x ∂μ k) (∫ x, g n m x ∂μ k) ≤ δ * (c + 1) := by
      rw [Real.dist_eq, ← integral_sub i1 i2]
      refine le_trans abs_integral_le_integral_abs ?_
      refine le_trans (integral_mono (g := fun x => δ * M03_limit_cut n x) (i1.sub i2).abs
        (i3.const_mul δ) hm) ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hN k hk).1.le hδ0.le
    have h4 : δ * (c + 1) = ε / 4 := by
      rw [hδ]
      field_simp
    calc dist (∫ x, f x ∂μ k) d
        ≤ dist (∫ x, f x ∂μ k) (∫ x, g n m x ∂μ k) + dist (∫ x, g n m x ∂μ k) d :=
          dist_triangle _ _ _
      _ < ε / 4 + ε / 4 := add_lt_add_of_le_of_lt (h4 ▸ h3) (hN k hk).2
      _ = ε / 2 := by ring
  refine ⟨N, fun k hk l hl => ?_⟩
  calc dist (∫ x, f x ∂μ k) (∫ x, f x ∂μ l)
      ≤ dist (∫ x, f x ∂μ k) d + dist (∫ x, f x ∂μ l) d := dist_triangle_right _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (key k hk) (key l hl)
    _ = ε := by ring

/-- A positive limit of integrals against measures is the integral against a measure. -/
theorem M03_limit_riesz (μ : ℕ → Measure E4) (hμ : ∀ k, IsFiniteMeasureOnCompacts (μ k))
    (h : ∀ f : E4 → ℝ, Continuous f → HasCompactSupport f →
      ∃ c, Tendsto (fun k => ∫ x, f x ∂μ k) atTop (𝓝 c)) :
    ∃ ν : Measure E4, IsFiniteMeasureOnCompacts ν ∧
      ∀ f : E4 → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun k => ∫ x, f x ∂μ k) atTop (𝓝 (∫ x, f x ∂ν)) := by
  have hL : ∀ f : C_c(E4, ℝ), ∃ c, Tendsto (fun k => ∫ x, f x ∂μ k) atTop (𝓝 c) :=
    fun f => h f f.continuous f.hasCompactSupport
  choose L hL using hL
  have hint : ∀ (f : C_c(E4, ℝ)) (k : ℕ), Integrable (fun x => f x) (μ k) := by
    intro f k
    have := hμ k
    exact f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  let Λ : C_c(E4, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := fun f g => by
        refine tendsto_nhds_unique (hL (f + g)) (((hL f).add (hL g)).congr fun k => ?_)
        rw [← integral_add (hint f k) (hint g k)]
        rfl
      map_smul' := fun a f => by
        refine tendsto_nhds_unique (hL (a • f)) (((hL f).const_smul a).congr fun k => ?_)
        rw [← integral_smul]
        rfl }
  have hpos : ∀ f : C_c(E4, ℝ), 0 ≤ f → 0 ≤ Λ f := fun f hf =>
    ge_of_tendsto' (hL f) fun k => integral_nonneg fun x => hf x
  refine ⟨RealRMK.rieszMeasure (PositiveLinearMap.mk₀ Λ hpos), inferInstance, fun f hf hfs => ?_⟩
  let fc : C_c(E4, ℝ) := ⟨⟨f, hf⟩, hfs⟩
  have := RealRMK.integral_rieszMeasure (PositiveLinearMap.mk₀ Λ hpos) fc
  have e : ∫ x, f x ∂(RealRMK.rieszMeasure (PositiveLinearMap.mk₀ Λ hpos)) = L fc := this
  rw [e]
  exact hL fc

/-- On a bounded open set the mass is the supremum of integrals of tests. -/
theorem M03_limit_open {W : Set E4} (hW : IsOpen W) (hb : Bornology.IsBounded W) :
    ∃ g : ℕ → E4 → ℝ, (∀ j, Continuous (g j) ∧ HasCompactSupport (g j) ∧ ∀ x, 0 ≤ g j x) ∧
      ∀ ν : Measure E4, IsFiniteMeasureOnCompacts ν →
        ν W = ⨆ j, ENNReal.ofReal (∫ x, g j x ∂ν) := by
  have hne : (Wᶜ).Nonempty := by
    obtain ⟨r, hr⟩ := hb.subset_closedBall 0
    obtain ⟨x, hx⟩ := NormedSpace.exists_lt_norm ℝ E4 r
    refine ⟨x, fun h => ?_⟩
    have := hr h
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  refine ⟨fun j x => min 1 ((j : ℝ) * Metric.infDist x Wᶜ), fun j => ?_, fun ν hν => ?_⟩
  all_goals
    have hz : ∀ (j : ℕ) (x : E4), x ∉ W → min 1 ((j : ℝ) * Metric.infDist x Wᶜ) = 0 := by
      intro j x hx
      rw [Metric.infDist_zero_of_mem (Set.mem_compl hx), mul_zero, min_eq_right zero_le_one]
    have hnn : ∀ (j : ℕ) (x : E4), 0 ≤ min 1 ((j : ℝ) * Metric.infDist x Wᶜ) := fun j x =>
      le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg)
    have hc : ∀ j : ℕ, Continuous fun x : E4 => min 1 ((j : ℝ) * Metric.infDist x Wᶜ) := fun j =>
      continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt _))
    have hs : ∀ j : ℕ, HasCompactSupport fun x : E4 => min 1 ((j : ℝ) * Metric.infDist x Wᶜ) :=
      fun j => HasCompactSupport.intro hb.isCompact_closure fun x hx =>
        hz j x fun h => hx (subset_closure h)
  · exact ⟨hc j, hs j, hnn j⟩
  · have hmono : Monotone fun (j : ℕ) (x : E4) =>
        ENNReal.ofReal (min 1 ((j : ℝ) * Metric.infDist x Wᶜ)) := by
      intro i j hij x
      exact ENNReal.ofReal_le_ofReal (min_le_min le_rfl
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hij) Metric.infDist_nonneg))
    have hsup : ∀ x, ⨆ j : ℕ, ENNReal.ofReal (min 1 ((j : ℝ) * Metric.infDist x Wᶜ))
        = W.indicator 1 x := by
      intro x
      by_cases hx : x ∈ W
      · rw [Set.indicator_of_mem hx]
        refine le_antisymm (iSup_le fun j => ?_) ?_
        · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (by simp)
        · have hd : 0 < Metric.infDist x Wᶜ :=
            (hW.isClosed_compl.notMem_iff_infDist_pos hne).1 (fun h => h hx)
          obtain ⟨j, hj⟩ := exists_nat_ge (Metric.infDist x Wᶜ)⁻¹
          refine le_iSup_of_le j ?_
          have : 1 ≤ (j : ℝ) * Metric.infDist x Wᶜ := by
            have := mul_le_mul_of_nonneg_right hj hd.le
            rwa [inv_mul_cancel₀ hd.ne'] at this
          rw [min_eq_left this]
          simp
      · rw [Set.indicator_of_notMem hx]
        refine le_antisymm (iSup_le fun j => ?_) bot_le
        rw [hz j x hx, ENNReal.ofReal_zero]
    calc ν W = ∫⁻ x, W.indicator 1 x ∂ν := (lintegral_indicator_one hW.measurableSet).symm
      _ = ∫⁻ x, ⨆ j : ℕ, ENNReal.ofReal (min 1 ((j : ℝ) * Metric.infDist x Wᶜ)) ∂ν :=
          lintegral_congr fun x => (hsup x).symm
      _ = ⨆ j : ℕ, ∫⁻ x, ENNReal.ofReal (min 1 ((j : ℝ) * Metric.infDist x Wᶜ)) ∂ν :=
          lintegral_iSup (fun j => (hc j).measurable.ennreal_ofReal) hmono
      _ = _ := by
          refine iSup_congr fun j => ?_
          rw [ofReal_integral_eq_lintegral_ofReal ((hc j).integrable_of_hasCompactSupport (hs j))
            (Eventually.of_forall (hnn j))]

/-- A measure-valued map is measurable if its integrals of tests are. -/
theorem M03_limit_measurable {D : Ω → Measure E4} (hD : ∀ ω, IsFiniteMeasureOnCompacts (D ω))
    (h : ∀ f : E4 → ℝ, Continuous f → HasCompactSupport f →
      Measurable fun ω => ∫ x, f x ∂D ω) : Measurable D := by
  have hopen : ∀ W : Set E4, IsOpen W → Bornology.IsBounded W → Measurable fun ω => D ω W := by
    intro W hW hb
    obtain ⟨g, hg, hν⟩ := M03_limit_open hW hb
    have : (fun ω => D ω W) = fun ω => ⨆ j, ENNReal.ofReal (∫ x, g j x ∂D ω) :=
      funext fun ω => hν _ (hD ω)
    rw [this]
    exact Measurable.iSup fun j => (h _ (hg j).1 (hg j).2.1).ennreal_ofReal
  have hres : ∀ n : ℕ, Measurable fun ω => (D ω).restrict (Metric.ball (0 : E4) n) := by
    intro n
    have : ∀ ω, IsFiniteMeasure ((D ω).restrict (Metric.ball (0 : E4) n)) := by
      intro ω
      have := hD ω
      exact ⟨by
        rw [Measure.restrict_apply_univ]
        exact (Metric.isBounded_ball.measure_lt_top)⟩
    refine Measurable.measure_of_isPiSystem (S := {s : Set E4 | IsOpen s})
      (BorelSpace.measurable_eq) isPiSystem_isOpen (fun s hs => ?_) ?_
    · change IsOpen s at hs
      simp only [Measure.restrict_apply (IsOpen.measurableSet hs)]
      exact hopen _ (IsOpen.inter hs Metric.isOpen_ball)
        (Metric.isBounded_ball.subset Set.inter_subset_right)
    · simp only [Measure.restrict_apply_univ]
      exact hopen _ Metric.isOpen_ball Metric.isBounded_ball
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hmono : Monotone fun n : ℕ => s ∩ Metric.ball (0 : E4) n := fun m n hmn =>
    Set.inter_subset_inter_right _ (Metric.ball_subset_ball (Nat.cast_le.2 hmn))
  have hU : ⋃ n : ℕ, s ∩ Metric.ball (0 : E4) n = s := by
    rw [← Set.inter_iUnion, Metric.iUnion_ball_nat, Set.inter_univ]
  have : (fun ω => D ω s) = fun ω => ⨆ n : ℕ, (D ω).restrict (Metric.ball (0 : E4) n) s := by
    funext ω
    conv_lhs => rw [← hU]
    rw [hmono.measure_iUnion]
    exact iSup_congr fun n => (Measure.restrict_apply hs).symm
  rw [this]
  exact Measurable.iSup fun n => (Measure.measurable_coe hs).comp (hres n)

/-- The `L²` bound for the integrals of a test, from the energy bound (M02). -/
theorem M03_limit_L2 (h2 : M02_energy) {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ) {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → E4 → Ω → ℝ} {F : E4 → Ω → ℝ} (hI : IsInput χ P X F)
    {b : ℕ} (hb : 1 ≤ b) {f : E4 → ℝ} (hf : Continuous f) (hfs : HasCompactSupport f)
    (hm : ∀ k, AEStronglyMeasurable (fun ω => ∫ x, f x ∂approxMeasure X b k ω) P) :
    (∀ k, MemLp (fun ω => ∫ x, f x ∂approxMeasure X b k ω) 2 P) ∧
      ∃ C : ℝ, ∀ k, ∫ ω, (∫ x, f x ∂approxMeasure X b k ω) ^ 2 ∂P ≤ C := by
  obtain ⟨n, hn1, hn⟩ := M03_limit_radius hfs
  obtain ⟨B, hB⟩ := hf.bounded_above_of_compact_support hfs
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0)
  obtain ⟨C, hC⟩ := h2 χ hχ Ω P X F hI b hb n
  have hr : (0 : ℝ) < 4 * (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    positivity
  set S : Set E4 := Metric.closedBall 0 n with hS
  set A : ℝ := B ^ 2 * (4 * (n : ℝ) ^ 2) with hA
  have hA0 : 0 ≤ A := mul_nonneg (sq_nonneg _) hr.le
  have key : ∀ k ω, ENNReal.ofReal ((∫ x, f x ∂approxMeasure X b k ω) ^ 2) ≤
      ENNReal.ofReal A * ∫⁻ x in S, ∫⁻ y in S, (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹
        ∂approxMeasure X b k ω ∂approxMeasure X b k ω := by
    intro k ω
    set μ := approxMeasure X b k ω with hμ
    have := M03_limit_finiteOnCompacts hI.scale b k ω
    rw [← hμ] at this
    have hfin : μ S ≠ ∞ := (isCompact_closedBall (0 : E4) n).measure_lt_top.ne
    have h1 : |∫ x, f x ∂μ| ≤ B * (μ S).toReal := by
      have e : ∫ x, f x ∂μ = ∫ x in S, f x ∂μ := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
        rw [hS, Metric.mem_closedBall, dist_zero_right, not_le] at hx
        exact hn x hx
      rw [e, ← Real.norm_eq_abs]
      exact norm_setIntegral_le_of_norm_le_const hfin.lt_top fun x _ => hB x
    set c : ℝ≥0∞ := (ENNReal.ofReal (4 * (n : ℝ) ^ 2))⁻¹ with hc
    have h2' : c * (μ S * μ S) ≤ ∫⁻ x in S, ∫⁻ y in S, (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹ ∂μ ∂μ := by
      have e : c * (μ S * μ S) = ∫⁻ _ in S, ∫⁻ _ in S, c ∂μ ∂μ := by
        rw [setLIntegral_const, setLIntegral_const, mul_assoc]
      rw [e]
      refine setLIntegral_mono' measurableSet_closedBall fun x hx => ?_
      refine setLIntegral_mono' measurableSet_closedBall fun y hy => ?_
      refine ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal ?_)
      rw [hS, Metric.mem_closedBall, dist_zero_right] at hx hy
      have : ‖x - y‖ ≤ 2 * n := (norm_sub_le _ _).trans (by linarith)
      nlinarith [norm_nonneg (x - y)]
    have h3 : ENNReal.ofReal ((∫ x, f x ∂μ) ^ 2) ≤ ENNReal.ofReal (B ^ 2) * (μ S * μ S) := by
      have e : μ S * μ S = ENNReal.ofReal ((μ S).toReal ^ 2) := by
        rw [sq, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
      rw [e, ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    refine h3.trans ?_
    rw [hA, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
    refine mul_le_mul_right ?_ _
    have e : μ S * μ S = ENNReal.ofReal (4 * (n : ℝ) ^ 2) * (c * (μ S * μ S)) := by
      rw [← mul_assoc, hc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hr).ne'
        ENNReal.ofReal_ne_top, one_mul]
    rw [e]
    exact mul_le_mul_right h2' _
  have bound : ∀ k, ∫⁻ ω, ENNReal.ofReal ((∫ x, f x ∂approxMeasure X b k ω) ^ 2) ∂P
      ≤ ENNReal.ofReal A * ENNReal.ofReal C := by
    intro k
    refine (lintegral_mono (key k)).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (hC k) _
  have hint : ∀ k, Integrable (fun ω => (∫ x, f x ∂approxMeasure X b k ω) ^ 2) P := by
    intro k
    refine ⟨(hm k).pow 2, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun ω => sq_nonneg _)).2 ((bound k).trans_lt ?_)⟩
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine ⟨fun k => (memLp_two_iff_integrable_sq (hm k)).2 (hint k),
    (ENNReal.ofReal A * ENNReal.ofReal C).toReal, fun k => ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => sq_nonneg _)
    (hint k).1]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (bound k)

theorem M03_limit_holds (h1 : M01_martingale) (h2 : M02_energy) : M03_limit := by
  classical
  intro χ hχ Ω _ P _ X F hI b hb
  obtain ⟨ℱ, hℱ⟩ := h1 χ hχ Ω P X F hI b hb
  set M : (E4 → ℝ) → ℕ → Ω → ℝ := fun f k ω => ∫ x, f x ∂approxMeasure X b k ω with hM
  have hmeas : ∀ f : E4 → ℝ, Continuous f → HasCompactSupport f → ∀ k, Measurable (M f k) :=
    fun f hf hfs k => (((hℱ f hf hfs).1.stronglyAdapted k).mono (ℱ.le k)).measurable
  have hconv : ∀ f : E4 → ℝ, Continuous f → HasCompactSupport f →
      ∃ Y : Ω → ℝ, MemLp Y 2 P ∧ (∀ᵐ ω ∂P, Tendsto (fun k => M f k ω) atTop (𝓝 (Y ω))) ∧
        Tendsto (fun k => eLpNorm (fun ω => M f k ω - Y ω) 2 P) atTop (𝓝 0) := by
    intro f hf hfs
    obtain ⟨hL, C, hC⟩ := M03_limit_L2 h2 hχ hI hb hf hfs
      fun k => (hmeas f hf hfs k).aestronglyMeasurable
    exact M03_limit_martingale (hℱ f hf hfs).1 hL hC
  obtain ⟨g, hg, happ⟩ := M03_limit_family
  set G : Set Ω := {ω | (∀ n, ∃ c, Tendsto (fun k => M (M03_limit_cut n) k ω) atTop (𝓝 c)) ∧
    ∀ n m, ∃ c, Tendsto (fun k => M (g n m) k ω) atTop (𝓝 c)} with hG
  have hGm : MeasurableSet G := by
    have e : G = (⋂ n, {ω | ∃ c, Tendsto (fun k => M (M03_limit_cut n) k ω) atTop (𝓝 c)}) ∩
        ⋂ n, ⋂ m, {ω | ∃ c, Tendsto (fun k => M (g n m) k ω) atTop (𝓝 c)} := by
      ext ω
      simp only [hG, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [e]
    refine MeasurableSet.inter (MeasurableSet.iInter fun n => ?_)
      (MeasurableSet.iInter fun n => MeasurableSet.iInter fun m => ?_)
    · exact measurableSet_exists_tendsto
        (hmeas _ (M03_limit_cut_cont n) (M03_limit_cut_supp n))
    · exact measurableSet_exists_tendsto (hmeas _ (hg n m).1 (hg n m).2)
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    have a1 : ∀ᵐ ω ∂P, ∀ n, ∃ c, Tendsto (fun k => M (M03_limit_cut n) k ω) atTop (𝓝 c) := by
      refine ae_all_iff.2 fun n => ?_
      obtain ⟨Y, -, hY, -⟩ := hconv _ (M03_limit_cut_cont n) (M03_limit_cut_supp n)
      exact hY.mono fun ω h => ⟨_, h⟩
    have a2 : ∀ᵐ ω ∂P, ∀ n m, ∃ c, Tendsto (fun k => M (g n m) k ω) atTop (𝓝 c) := by
      refine ae_all_iff.2 fun n => ae_all_iff.2 fun m => ?_
      obtain ⟨Y, -, hY, -⟩ := hconv _ (hg n m).1 (hg n m).2
      exact hY.mono fun ω h => ⟨_, h⟩
    filter_upwards [a1, a2] with ω x y using ⟨x, y⟩
  have hfc : ∀ k ω, IsFiniteMeasureOnCompacts (approxMeasure X b k ω) :=
    fun k ω => M03_limit_finiteOnCompacts hI.scale b k ω
  have hex : ∀ ω, ω ∈ G → ∃ ν : Measure E4, IsFiniteMeasureOnCompacts ν ∧
      ∀ f : E4 → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun k => M f k ω) atTop (𝓝 (∫ x, f x ∂ν)) := by
    intro ω hω
    refine M03_limit_riesz (fun k => approxMeasure X b k ω) (fun k => hfc k ω) fun f hf hfs => ?_
    exact M03_limit_allTests (fun k => approxMeasure X b k ω) (fun k => hfc k ω) g hg happ
      hω.1 hω.2 f hf hfs
  set D : Ω → Measure E4 := fun ω => if h : ω ∈ G then (hex ω h).choose else 0 with hD
  have hDfc : ∀ ω, IsFiniteMeasureOnCompacts (D ω) := by
    intro ω
    simp only [hD]
    split_ifs with h
    · exact (hex ω h).choose_spec.1
    · infer_instance
  have hDlim : ∀ ω ∈ G, ∀ f : E4 → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun k => M f k ω) atTop (𝓝 (∫ x, f x ∂D ω)) := by
    intro ω hω
    have e : D ω = (hex ω hω).choose := by simp only [hD, dite_eq_left hω]
    rw [e]
    exact (hex ω hω).choose_spec.2
  have hDm : Measurable D := by
    refine M03_limit_measurable hDfc fun f hf hfs => ?_
    refine measurable_of_tendsto_metrizable (f := fun k => G.indicator (M f k))
      (fun k => (hmeas f hf hfs k).indicator hGm) (tendsto_pi_nhds.2 fun ω => ?_)
    by_cases hω : ω ∈ G
    · simp only [Set.indicator_of_mem hω]
      exact hDlim ω hω f hf hfs
    · have e : D ω = 0 := by simp only [hD, dite_eq_right hω]
      simp only [Set.indicator_of_notMem hω, e, integral_zero_measure]
      exact tendsto_const_nhds
  refine ⟨D, hDm, ?_, ?_, ?_⟩
  · refine Eventually.of_forall fun ω => ?_
    have := hDfc ω
    infer_instance
  · filter_upwards [hGae] with ω hω
    exact hDlim ω hω
  · intro f hf hfs
    obtain ⟨Y, hYL, hY, hY2⟩ := hconv f hf hfs
    have e : Y =ᵐ[P] fun ω => ∫ x, f x ∂D ω := by
      filter_upwards [hY, hGae] with ω h hω
      exact tendsto_nhds_unique h (hDlim ω hω f hf hfs)
    refine ⟨hYL.ae_eq e, hY2.congr fun k => eLpNorm_congr_ae ?_⟩
    filter_upwards [e] with ω h
    simp only [hM, h]

end D4
