-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
M04, the properties of the limit measures (l.522-526). The mean passes to the
limit in `L²`; the order `b ≤ b'` holds at every finite step; the mass grows
polynomially by first moments on dyadic balls; the energy bound passes to the
limit by weak convergence of the product measures and lower semicontinuity;
stationarity follows from the equality of the laws of the translated field.
-/
import D4.Proofs.M03_limit
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Probability.Process.FiniteDimensionalLaws

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap BoundedContinuousFunction

namespace D4

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The density at step `k` of the field `Z`. -/
noncomputable def M04_properties_dens (b k : ℕ) (Z : ℝ≥0 → E4 → ℝ) : E4 → ℝ≥0∞ :=
  Set.indicator {x : E4 | ∀ l : ℝ≥0, l ≤ k → Z l x - 2 * (l : ℝ) ≤ b} fun x =>
    ENNReal.ofReal (((b : ℝ) + 2 * k - Z k x) * Real.exp (2 * Z k x - 2 * k))

/-- The same density with the barrier checked on a sequence of times. -/
noncomputable def M04_properties_densC (b k : ℕ) (q : ℕ → ℝ≥0) (Z : ℝ≥0 → E4 → ℝ) :
    E4 → ℝ≥0∞ :=
  Set.indicator {x : E4 | ∀ m, Z (q m) x - 2 * (q m : ℝ) ≤ b} fun x =>
    ENNReal.ofReal (((b : ℝ) + 2 * k - Z k x) * Real.exp (2 * Z k x - 2 * k))

/-- A dense sequence of times in `[0, k]`. -/
noncomputable def M04_properties_times (k : ℕ) : ℕ → ℝ≥0 := fun m =>
  have : Nonempty (Set.Iic (k : ℝ≥0)) := ⟨⟨0, Set.mem_Iic.2 zero_le⟩⟩
  (TopologicalSpace.denseSeq (Set.Iic (k : ℝ≥0)) m).1

theorem M04_properties_dens_eq (b k : ℕ) (Z : ℝ≥0 → E4 → ℝ)
    (hZ : ∀ x, Continuous fun l => Z l x) :
    M04_properties_dens b k Z = M04_properties_densC b k (M04_properties_times k) Z := by
  have : Nonempty (Set.Iic (k : ℝ≥0)) := ⟨⟨0, Set.mem_Iic.2 zero_le⟩⟩
  have e : {x : E4 | ∀ l : ℝ≥0, l ≤ k → Z l x - 2 * (l : ℝ) ≤ b}
      = {x : E4 | ∀ m, Z (M04_properties_times k m) x
          - 2 * (M04_properties_times k m : ℝ) ≤ b} := by
    ext x
    constructor
    · intro h m
      exact h _ (TopologicalSpace.denseSeq (Set.Iic (k : ℝ≥0)) m).2
    · intro h l hl
      have hc : IsClosed {t : Set.Iic (k : ℝ≥0) | Z t.1 x - 2 * (t.1 : ℝ) ≤ b} :=
        isClosed_le (((hZ x).comp continuous_subtype_val).sub
          (continuous_const.mul (NNReal.continuous_coe.comp continuous_subtype_val)))
          continuous_const
      exact (TopologicalSpace.denseRange_denseSeq (Set.Iic (k : ℝ≥0))).induction_on
        (p := fun t => Z t.1 x - 2 * (t.1 : ℝ) ≤ b) ⟨l, hl⟩ hc h
  unfold M04_properties_dens M04_properties_densC
  rw [e]

theorem M04_properties_densC_measurable {α : Type*} [MeasurableSpace α] (b k : ℕ)
    (q : ℕ → ℝ≥0) (Z : α → ℝ≥0 → E4 → ℝ)
    (hZ : ∀ l, Measurable fun p : α × E4 => Z p.1 l p.2) :
    Measurable fun p : α × E4 => M04_properties_densC b k q (Z p.1) p.2 := by
  have e : (fun p : α × E4 => M04_properties_densC b k q (Z p.1) p.2)
      = Set.indicator {p : α × E4 | ∀ m, Z p.1 (q m) p.2 - 2 * (q m : ℝ) ≤ b} fun p =>
        ENNReal.ofReal (((b : ℝ) + 2 * k - Z p.1 k p.2) * Real.exp (2 * Z p.1 k p.2 - 2 * k)) :=
    rfl
  rw [e]
  refine Measurable.indicator ?_ ?_
  · exact ((measurable_const.sub (hZ k)).mul
      (Real.measurable_exp.comp ((measurable_const.mul (hZ k)).sub
          measurable_const))).ennreal_ofReal
  · have : {p : α × E4 | ∀ m, Z p.1 (q m) p.2 - 2 * (q m : ℝ) ≤ b}
        = ⋂ m, {p : α × E4 | Z p.1 (q m) p.2 - 2 * (q m : ℝ) ≤ b} := by
      ext p
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rw [this]
    exact MeasurableSet.iInter fun m =>
      measurableSet_le ((hZ (q m)).sub measurable_const) measurable_const

theorem M04_properties_densC_lt_top (b k : ℕ) (q : ℕ → ℝ≥0) (Z : ℝ≥0 → E4 → ℝ) (x : E4) :
    M04_properties_densC b k q Z x < ∞ :=
  lt_of_le_of_lt (Set.indicator_le_self _ _ x) ENNReal.ofReal_lt_top

/-- The field is jointly measurable in the sample and the point. -/
theorem M04_properties_joint {χ : ℝ → ℝ} {P : Measure Ω} {X : ℝ≥0 → E4 → Ω → ℝ}
    (hX : IsScaleField χ P X) (l : ℝ≥0) : Measurable fun p : Ω × E4 => X l p.2 p.1 := by
  have h := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun (x : E4) (ω : Ω) => X l x ω)
    (fun ω => (hX.continuous ω).comp (continuous_const.prodMk continuous_id))
    (fun x => (hX.measurable l x).stronglyMeasurable)
  exact h.measurable.comp measurable_swap

theorem M04_properties_approx_eq {χ : ℝ → ℝ} {P : Measure Ω} {X : ℝ≥0 → E4 → Ω → ℝ}
    (hX : IsScaleField χ P X) (b k : ℕ) (ω : Ω) :
    approxMeasure X b k ω = volume.withDensity
      (M04_properties_densC b k (M04_properties_times k) fun l x => X l x ω) := by
  rw [← M04_properties_dens_eq b k (fun l x => X l x ω) fun x =>
    (hX.continuous ω).comp (continuous_id.prodMk continuous_const)]
  rfl

/-- The energy at step `k` is a measurable function of the sample. -/
theorem M04_properties_energy_measurable {χ : ℝ → ℝ} {P : Measure Ω} {X : ℝ≥0 → E4 → Ω → ℝ}
    (hX : IsScaleField χ P X) (b k : ℕ) (R : ℝ) :
    Measurable fun ω => ∫⁻ x in Metric.closedBall (0 : E4) R,
      ∫⁻ y in Metric.closedBall (0 : E4) R, (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹
        ∂approxMeasure X b k ω ∂approxMeasure X b k ω := by
  obtain ⟨d, hd⟩ : ∃ d : Ω → E4 → ℝ≥0∞, d = fun ω =>
      M04_properties_densC b k (M04_properties_times k) fun l x => X l x ω := ⟨_, rfl⟩
  have hdj : Measurable fun p : Ω × E4 => d p.1 p.2 := by
    rw [hd]
    exact M04_properties_densC_measurable b k _ (fun ω l x => X l x ω) (M04_properties_joint hX)
  have hA : ∀ ω, approxMeasure X b k ω = volume.withDensity (d ω) := fun ω => by
    rw [hd]
    exact M04_properties_approx_eq hX b k ω
  have hdx : ∀ ω, Measurable (d ω) := fun ω => hdj.comp measurable_prodMk_left
  have hK : Measurable fun p : E4 × E4 => (ENNReal.ofReal (‖p.1 - p.2‖ ^ 2))⁻¹ :=
    (((measurable_fst.sub measurable_snd).norm.pow_const 2).ennreal_ofReal).inv
  have hin : Measurable fun p : Ω × E4 => ∫⁻ y in Metric.closedBall (0 : E4) R,
      d p.1 y * (ENNReal.ofReal (‖p.2 - y‖ ^ 2))⁻¹ := by
    have h1 : Measurable fun q : (Ω × E4) × E4 => d q.1.1 q.2 := by
      exact hdj.comp (measurable_fst.fst.prodMk measurable_snd)
    have h2 : Measurable fun q : (Ω × E4) × E4 => (ENNReal.ofReal (‖q.1.2 - q.2‖ ^ 2))⁻¹ := by
      exact (((measurable_fst.snd.sub measurable_snd).norm.pow_const 2).ennreal_ofReal).inv
    exact (h1.mul h2).lintegral_prod_right'
  have e : (fun ω => ∫⁻ x in Metric.closedBall (0 : E4) R,
      ∫⁻ y in Metric.closedBall (0 : E4) R, (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹
        ∂approxMeasure X b k ω ∂approxMeasure X b k ω)
      = fun ω => ∫⁻ x in Metric.closedBall (0 : E4) R, d ω x *
          ∫⁻ y in Metric.closedBall (0 : E4) R, d ω y * (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹ := by
    funext ω
    rw [hA]
    have i : ∀ x : E4, ∫⁻ y in Metric.closedBall (0 : E4) R, (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹
          ∂volume.withDensity (d ω)
        = ∫⁻ y in Metric.closedBall (0 : E4) R, d ω y * (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹ :=
      fun x => setLIntegral_withDensity_eq_setLIntegral_mul volume (hdx ω)
        (hK.comp measurable_prodMk_left) measurableSet_closedBall
    rw [lintegral_congr i]
    exact setLIntegral_withDensity_eq_setLIntegral_mul volume (hdx ω)
      (hin.comp measurable_prodMk_left) measurableSet_closedBall
  rw [e]
  exact ((hdj.mul hin).lintegral_prod_right')

/-- Lower semicontinuity of the energy under vague convergence. -/
theorem M04_properties_lsc (μ : ℕ → Measure E4) (ν : Measure E4)
    (hμ : ∀ k, IsFiniteMeasureOnCompacts (μ k)) (hν : IsFiniteMeasureOnCompacts ν)
    (h : ∀ f : E4 → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun k => ∫ x, f x ∂μ k) atTop (𝓝 (∫ x, f x ∂ν))) (n : ℕ) :
    ∫⁻ x in Metric.closedBall (0 : E4) n, ∫⁻ y in Metric.closedBall (0 : E4) n,
        (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹ ∂ν ∂ν ≤
      liminf (fun k => ∫⁻ x in Metric.closedBall (0 : E4) ((n : ℝ) + 1),
        ∫⁻ y in Metric.closedBall (0 : E4) ((n : ℝ) + 1),
          (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹ ∂μ k ∂μ k) atTop := by
  set w : E4 → ℝ≥0∞ := fun x => ENNReal.ofReal (M03_limit_cut n x) with hw
  have hwm : Measurable w := (M03_limit_cut_cont n).measurable.ennreal_ofReal
  have hup : ∀ m : Measure E4,
      m.withDensity w ≤ m.restrict (Metric.closedBall (0 : E4) ((n : ℝ) + 1)) := by
    intro m
    rw [← withDensity_indicator_one measurableSet_closedBall]
    refine withDensity_mono (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Metric.closedBall (0 : E4) ((n : ℝ) + 1)
    · rw [Set.indicator_of_mem hx]
      exact (ENNReal.ofReal_le_ofReal (M03_limit_cut_le_one n x)).trans (by simp)
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      simp [hw, M03_limit_cut_eq_zero hx.le]
  have hlow : ν.restrict (Metric.closedBall (0 : E4) n) ≤ ν.withDensity w := by
    rw [← withDensity_indicator_one measurableSet_closedBall]
    refine withDensity_mono (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Metric.closedBall (0 : E4) n
    · rw [Set.indicator_of_mem hx]
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      simp [hw, M03_limit_cut_eq_one hx]
    · rw [Set.indicator_of_notMem hx]
      exact bot_le
  have hfin : ∀ m : Measure E4, IsFiniteMeasureOnCompacts m →
      IsFiniteMeasure (m.withDensity w) := by
    intro m hm
    refine ⟨lt_of_le_of_lt (hup m Set.univ) ?_⟩
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall _ _).measure_lt_top
  have : ∀ k, IsFiniteMeasure ((μ k).withDensity w) := fun k => hfin _ (hμ k)
  have : IsFiniteMeasure (ν.withDensity w) := hfin _ hν
  let ρk : ℕ → FiniteMeasure E4 := fun k => ⟨(μ k).withDensity w, inferInstance⟩
  let ρ : FiniteMeasure E4 := ⟨ν.withDensity w, inferInstance⟩
  have hint : ∀ (m : Measure E4) (f : E4 → ℝ),
      ∫ x, f x ∂m.withDensity w = ∫ x, M03_limit_cut n x * f x ∂m := by
    intro m f
    rw [integral_withDensity_eq_integral_toReal_smul hwm
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hw, ENNReal.toReal_ofReal (M03_limit_cut_nonneg n x), smul_eq_mul]
  have hweak : Tendsto ρk atTop (𝓝 ρ) := by
    refine FiniteMeasure.tendsto_of_forall_integral_tendsto fun f => ?_
    show Tendsto (fun k => ∫ x, f x ∂(μ k).withDensity w) atTop (𝓝 (∫ x, f x ∂ν.withDensity w))
    simp only [hint]
    exact h _ ((M03_limit_cut_cont n).mul f.continuous) (M03_limit_cut_supp n).mul_right
  set K : E4 × E4 → ℝ≥0∞ := fun z => (ENNReal.ofReal (‖z.1 - z.2‖ ^ 2))⁻¹ with hK
  have hKm : Measurable K :=
    (((measurable_fst.sub measurable_snd).norm.pow_const 2).ennreal_ofReal).inv
  have h1 : ∫⁻ x in Metric.closedBall (0 : E4) n, ∫⁻ y in Metric.closedBall (0 : E4) n,
      (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹ ∂ν ∂ν
      ≤ ∫⁻ z, K z ∂(ν.withDensity w).prod (ν.withDensity w) := by
    rw [lintegral_prod _ hKm.aemeasurable]
    exact lintegral_mono' hlow fun x => lintegral_mono' hlow le_rfl
  refine h1.trans ?_
  set G : ℕ → E4 × E4 → ℝ := fun M z => (max (‖z.1 - z.2‖ ^ 2) (1 / ((M : ℝ) + 1)))⁻¹ with hG
  have hpos : ∀ M : ℕ, (0 : ℝ) < 1 / ((M : ℝ) + 1) := fun M => by positivity
  have hmpos : ∀ (M : ℕ) z, 0 < max (‖(z : E4 × E4).1 - z.2‖ ^ 2) (1 / ((M : ℝ) + 1)) :=
    fun M z => lt_of_lt_of_le (hpos M) (le_max_right _ _)
  have hGc : ∀ M, Continuous (G M) := fun M =>
    Continuous.inv₀ (((continuous_fst.sub continuous_snd).norm.pow 2).max continuous_const)
      fun z => (hmpos M z).ne'
  have hG0 : ∀ M z, 0 ≤ G M z := fun M z => inv_nonneg.2 (hmpos M z).le
  have hGb : ∀ M z, ‖G M z‖ ≤ (M : ℝ) + 1 := by
    intro M z
    rw [Real.norm_of_nonneg (hG0 M z)]
    refine inv_le_of_inv_le₀ (by positivity) ?_
    rw [inv_eq_one_div]
    exact le_max_right _ _
  have hmono : Monotone fun (M : ℕ) (z : E4 × E4) => ENNReal.ofReal (G M z) := by
    intro i j hij z
    refine ENNReal.ofReal_le_ofReal (inv_anti₀ (hmpos j z) (max_le_max le_rfl ?_))
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hGK : ∀ M z, ENNReal.ofReal (G M z) ≤ K z := by
    intro M z
    have : ENNReal.ofReal (G M z)
        = (ENNReal.ofReal (max (‖z.1 - z.2‖ ^ 2) (1 / ((M : ℝ) + 1))))⁻¹ :=
      ENNReal.ofReal_inv_of_pos (hmpos M z)
    rw [this]
    exact ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hsup : ∀ z, ⨆ M, ENNReal.ofReal (G M z) = K z := by
    intro z
    refine le_antisymm (iSup_le fun M => hGK M z) ?_
    rcases eq_or_lt_of_le (sq_nonneg ‖z.1 - z.2‖) with h0 | h0
    · have : ∀ M : ℕ, ENNReal.ofReal (G M z) = (M : ℝ≥0∞) + 1 := by
        intro M
        have : G M z = (M : ℝ) + 1 := by
          simp only [hG]
          rw [← h0, max_eq_right (hpos M).le, one_div, inv_inv]
        rw [this, ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one]
      have htop : ⨆ M, ENNReal.ofReal (G M z) = ∞ := by
        refine top_le_iff.1 ?_
        rw [← ENNReal.iSup_natCast]
        exact iSup_mono fun M => by rw [this]; exact le_self_add
      rw [htop]
      exact le_top
    · obtain ⟨M, hM⟩ := exists_nat_one_div_lt h0
      refine le_iSup_of_le M (le_of_eq ?_)
      simp only [hG, hK]
      rw [max_eq_left hM.le, ENNReal.ofReal_inv_of_pos h0]
  have h2 : ∫⁻ z, K z ∂(ν.withDensity w).prod (ν.withDensity w)
      = ⨆ M, ∫⁻ z, ENNReal.ofReal (G M z) ∂(ν.withDensity w).prod (ν.withDensity w) := by
    rw [← lintegral_iSup (fun M => (hGc M).measurable.ennreal_ofReal) hmono]
    exact lintegral_congr fun z => (hsup z).symm
  rw [h2]
  refine iSup_le fun M => ?_
  rcases eq_or_ne ρ 0 with h0 | h0
  · have e : ν.withDensity w = 0 := congrArg (fun m : FiniteMeasure E4 => (m : Measure E4)) h0
    rw [e, Measure.zero_prod, lintegral_zero_measure]
    exact bot_le
  set g : (E4 × E4) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (G M) (hGc M) ((M : ℝ) + 1) (hGb M) with hg
  have hsmul : ∀ m : FiniteMeasure E4,
      ∫ z, g z ∂(m : Measure E4).prod (m : Measure E4)
        = (m.mass : ℝ) ^ 2 *
          ∫ z, g z ∂((m.normalize.prod m.normalize : ProbabilityMeasure (E4 × E4))
            : Measure (E4 × E4)) := by
    intro m
    have e : (m : Measure E4) = (m.mass : ℝ≥0∞) • (m.normalize : Measure E4) := by
      conv_lhs => rw [m.self_eq_mass_smul_normalize]
      rfl
    rw [ProbabilityMeasure.toMeasure_prod]
    conv_lhs => rw [e]
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      integral_smul_measure, ENNReal.toReal_mul, ENNReal.coe_toReal, smul_eq_mul, sq]
  have hconv : Tendsto (fun k => ∫ z, g z ∂(ρk k : Measure E4).prod (ρk k : Measure E4)) atTop
      (𝓝 (∫ z, g z ∂(ρ : Measure E4).prod (ρ : Measure E4))) := by
    simp only [hsmul]
    have hn := FiniteMeasure.tendsto_normalize_of_tendsto hweak h0
    have hp : Tendsto (fun k => (ρk k).normalize.prod (ρk k).normalize) atTop
        (𝓝 (ρ.normalize.prod ρ.normalize)) :=
      (ProbabilityMeasure.continuous_prod.tendsto (ρ.normalize, ρ.normalize)).comp
        (hn.prodMk_nhds hn)
    exact ((NNReal.tendsto_coe.2 hweak.mass).pow 2).mul
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hp g)
  have hof : ∀ m : Measure E4, IsFiniteMeasure m →
      ∫⁻ z, ENNReal.ofReal (G M z) ∂m.prod m = ENNReal.ofReal (∫ z, g z ∂m.prod m) := by
    intro m hm
    exact (ofReal_integral_eq_lintegral_ofReal (g.integrable (m.prod m))
      (Eventually.of_forall (hG0 M))).symm
  have hle : ∀ k, ENNReal.ofReal (∫ z, g z ∂(ρk k : Measure E4).prod (ρk k : Measure E4))
      ≤ ∫⁻ x in Metric.closedBall (0 : E4) ((n : ℝ) + 1),
        ∫⁻ y in Metric.closedBall (0 : E4) ((n : ℝ) + 1),
          (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹ ∂μ k ∂μ k := by
    intro k
    show ENNReal.ofReal (∫ z, g z ∂((μ k).withDensity w).prod ((μ k).withDensity w)) ≤ _
    rw [← hof _ inferInstance, lintegral_prod _ (hGc M).measurable.ennreal_ofReal.aemeasurable]
    exact lintegral_mono' (hup _) fun x => lintegral_mono' (hup _) fun y => hGK M (x, y)
  rw [hof _ inferInstance]
  have := ENNReal.tendsto_ofReal hconv
  change ENNReal.ofReal (∫ z, g z ∂(ρ : Measure E4).prod (ρ : Measure E4)) ≤ _
  rw [← this.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall hle)

/-- The law of the whole field is invariant under translations. -/
theorem M04_properties_identDistrib {χ : ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → E4 → Ω → ℝ} (hX : IsScaleField χ P X) (z : E4) :
    IdentDistrib (fun ω (p : ℝ≥0 × E4) => X p.1 (p.2 + z) ω)
      (fun ω (p : ℝ≥0 × E4) => X p.1 p.2 ω) P P := by
  have hm : ∀ w : E4, Measurable fun ω (p : ℝ≥0 × E4) => X p.1 (p.2 + w) ω := fun w =>
    Measurable.of_eval fun p => hX.measurable _ _
  have hg : ∀ w : E4, IsGaussianProcess (fun (p : ℝ≥0 × E4) ω => X p.1 (p.2 + w) ω) P :=
    fun w => hX.gaussian.comp_right (fun p : ℝ≥0 × E4 => (p.1, p.2 + w))
  have hmem : ∀ (l : ℝ≥0) (x : E4), MemLp (X l x) 2 P := fun l x =>
    (hX.gaussian.hasGaussianLaw_eval (l, x)).memLp_two
  have key : ∀ (w : E4) (I : Finset (ℝ≥0 × E4)) (L : StrongDual ℝ (I → ℝ)) (c : I → ℝ),
      (∀ y : I → ℝ, L y = ∑ k, y k * c k) →
      (∫ ω, L (I.restrict (fun p : ℝ≥0 × E4 => X p.1 (p.2 + w) ω)) ∂P = 0) ∧
      (∫ ω, (L (I.restrict (fun p : ℝ≥0 × E4 => X p.1 (p.2 + w) ω))) ^ 2 ∂P
        = ∑ k : I, ∑ l : I, c k * c l *
            ∫ r in (0 : ℝ)..(min k.1.1 l.1.1 : ℝ≥0),
              kappa χ (Real.exp r • (k.1.2 - l.1.2))) := by
    intro w I L c hLc
    have hval : ∀ ω, L (I.restrict (fun p : ℝ≥0 × E4 => X p.1 (p.2 + w) ω))
        = ∑ k : I, X k.1.1 (k.1.2 + w) ω * c k := fun ω => hLc _
    constructor
    · simp only [hval]
      rw [integral_finsetSum _ fun k _ => ((hmem _ _).integrable one_le_two).mul_const _]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [integral_mul_const, hX.centred, zero_mul]
    · have hsq : ∀ ω, (L (I.restrict (fun p : ℝ≥0 × E4 => X p.1 (p.2 + w) ω))) ^ 2
          = ∑ k : I, ∑ l : I,
            c k * c l * (X k.1.1 (k.1.2 + w) ω * X l.1.1 (l.1.2 + w) ω) := by
        intro ω
        rw [hval, sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      have hint : ∀ k l : I, Integrable (fun ω =>
          c k * c l * (X k.1.1 (k.1.2 + w) ω * X l.1.1 (l.1.2 + w) ω)) P := fun k l =>
        ((hmem _ _).integrable_mul (hmem _ _)).const_mul _
      simp only [hsq]
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint k l]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun l _ => hint k l]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [integral_const_mul, hX.covariance, add_sub_add_right_eq_sub]
  have h0 : (fun ω (p : ℝ≥0 × E4) => X p.1 p.2 ω) = fun ω (p : ℝ≥0 × E4) => X p.1 (p.2 + 0) ω := by
    simp only [add_zero]
  rw [h0]
  refine (identDistrib_iff_forall_finset_identDistrib (hm z).aemeasurable
    (hm 0).aemeasurable).2 fun I => ?_
  have hmI : ∀ w : E4, Measurable fun ω => I.restrict (fun p : ℝ≥0 × E4 => X p.1 (p.2 + w) ω) :=
    fun w => (Finset.measurable_restrict _).comp (hm w)
  refine ⟨(hmI z).aemeasurable, (hmI 0).aemeasurable, ?_⟩
  have hG : ∀ w : E4, IsGaussian
      (P.map fun ω => I.restrict (fun p : ℝ≥0 × E4 => X p.1 (p.2 + w) ω)) :=
    fun w => ((hg w).hasGaussianLaw I).isGaussian_map
  have := hG z
  have := hG 0
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  set c : I → ℝ := fun k => L (Pi.single k 1) with hc
  have hLc : ∀ y : I → ℝ, L y = ∑ k, y k * c k := by
    intro y
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (Pi.single k (y k) : I → ℝ) = y k • Pi.single k 1 := by
      rw [← Pi.single_smul', smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul]
  have hmean : ∀ w : E4,
      ∫ y, L y ∂(P.map fun ω => I.restrict (fun p : ℝ≥0 × E4 => X p.1 (p.2 + w) ω)) = 0 := by
    intro w
    rw [integral_map (hmI w).aemeasurable L.continuous.aestronglyMeasurable]
    exact (key w I L c hLc).1
  have hvar : ∀ w : E4,
      variance L (P.map fun ω => I.restrict (fun p : ℝ≥0 × E4 => X p.1 (p.2 + w) ω))
        = ∑ k : I, ∑ l : I, c k * c l *
            ∫ r in (0 : ℝ)..(min k.1.1 l.1.1 : ℝ≥0),
              kappa χ (Real.exp r • (k.1.2 - l.1.2)) := by
    intro w
    rw [variance_map L.continuous.aemeasurable (hmI w).aemeasurable,
      variance_of_integral_eq_zero (L.continuous.measurable.comp (hmI w)).aemeasurable
        (key w I L c hLc).1]
    exact (key w I L c hLc).2
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    IsGaussian.map_eq_gaussianReal L, IsGaussian.map_eq_gaussianReal L, hmean, hmean, hvar, hvar]

/-- The integral of a translated test has the law of the integral of the test, at
each finite step. -/
theorem M04_properties_stationary_step {χ : ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → E4 → Ω → ℝ} (hX : IsScaleField χ P X) (b k : ℕ) (z : E4) (f : E4 → ℝ)
    (hf : Continuous f) :
    IdentDistrib (fun ω => ∫ x, f (x - z) ∂approxMeasure X b k ω)
      (fun ω => ∫ x, f x ∂approxMeasure X b k ω) P P := by
  set q := M04_properties_times k with hq
  set s := (stronglyMeasurable_id : StronglyMeasurable (id : E4 → E4)).approx with hs
  set Y : (ℝ≥0 × E4 → ℝ) → ℝ≥0 → E4 → ℝ := fun ξ l u =>
    liminf (fun n => ξ (l, s n u)) atTop with hY
  have hYm : ∀ l, Measurable fun p : (ℝ≥0 × E4 → ℝ) × E4 => Y p.1 l p.2 := by
    intro l
    refine Measurable.liminf fun n => ?_
    have : Countable (s n).range := inferInstance
    have h1 : Measurable fun r : (ℝ≥0 × E4 → ℝ) × (s n).range => r.1 (l, r.2.1) :=
      measurable_from_prod_countable_left fun y => measurable_pi_apply (l, y.1)
    have h2 : Measurable fun p : (ℝ≥0 × E4 → ℝ) × E4 =>
        ((p.1, ⟨s n p.2, (s n).mem_range_self _⟩) : (ℝ≥0 × E4 → ℝ) × (s n).range) :=
      measurable_fst.prodMk (((s n).measurable.comp measurable_snd).subtype_mk)
    exact h1.comp h2
  set Φ : (ℝ≥0 × E4 → ℝ) → ℝ := fun ξ =>
    ∫ u, (M04_properties_densC b k q (Y ξ) u).toReal * f u with hΦ
  have hΦm : Measurable Φ := by
    have h : Measurable fun p : (ℝ≥0 × E4 → ℝ) × E4 =>
        (M04_properties_densC b k q (Y p.1) p.2).toReal * f p.2 :=
      (M04_properties_densC_measurable b k q Y hYm).ennreal_toReal.mul
        (hf.measurable.comp measurable_snd)
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hYc : ∀ (w : E4) (ω : Ω), Y (fun p => X p.1 (p.2 + w) ω) = fun l x => X l (x + w) ω := by
    intro w ω
    funext l u
    have hc : Continuous fun x : E4 => X l (x + w) ω :=
      (hX.continuous ω).comp (continuous_const.prodMk (continuous_id.add continuous_const))
    exact ((hc.tendsto u).comp (stronglyMeasurable_id.tendsto_approx u)).liminf_eq
  have hint : ∀ (ω : Ω) (g : E4 → ℝ), ∫ x, g x ∂approxMeasure X b k ω
      = ∫ x, (M04_properties_densC b k q (fun l y => X l y ω) x).toReal * g x := by
    intro ω g
    rw [M04_properties_approx_eq hX, ← hq]
    have hdx : Measurable (M04_properties_densC b k q fun l y => X l y ω) :=
      (M04_properties_densC_measurable b k q (fun ω l x => X l x ω)
        (M04_properties_joint hX)).comp measurable_prodMk_left
    exact integral_withDensity_eq_integral_toReal_smul hdx
      (Eventually.of_forall (M04_properties_densC_lt_top b k q _)) g
  have e0 : (fun ω => ∫ x, f x ∂approxMeasure X b k ω)
      = fun ω => Φ (fun p => X p.1 p.2 ω) := by
    funext ω
    have h := hYc 0 ω
    simp only [add_zero] at h
    rw [hint]
    simp only [hΦ, h]
  have ez : (fun ω => ∫ x, f (x - z) ∂approxMeasure X b k ω)
      = fun ω => Φ (fun p => X p.1 (p.2 + z) ω) := by
    funext ω
    rw [hint]
    simp only [hΦ, hYc z ω]
    rw [← integral_add_right_eq_self
      (fun x => (M04_properties_densC b k q (fun l y => X l y ω) x).toReal * f (x - z)) z]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [add_sub_cancel_right]
    rfl
  rw [e0, ez]
  exact (M04_properties_identDistrib hX z).comp hΦm

/-- Mean of the limit (the `L²` convergence and the mean at finite steps). -/
theorem M04_properties_mean (h1 : M01_martingale) {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ)
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → E4 → Ω → ℝ} {F : E4 → Ω → ℝ}
    (hI : IsInput χ P X F) {b : ℕ} (hb : 1 ≤ b) {D : Ω → Measure E4}
    (hD : IsBarrierMeasure P X b D) (f : E4 → ℝ) (hf : Continuous f)
    (hfs : HasCompactSupport f) :
    ∫ ω, ∫ x, f x ∂D ω ∂P = (b : ℝ) * ∫ x, f x := by
  obtain ⟨ℱ, hℱ⟩ := h1 χ hχ Ω P X F hI b hb
  obtain ⟨hmart, hmean⟩ := hℱ f hf hfs
  obtain ⟨hL, hconv⟩ := hD.l2 f hf hfs
  have hMm : ∀ k, AEStronglyMeasurable (fun ω => ∫ x, f x ∂approxMeasure X b k ω) P :=
    fun k => (hmart.integrable k).1
  have h : Tendsto (fun k => ∫ ω, ∫ x, f x ∂approxMeasure X b k ω ∂P) atTop
      (𝓝 (∫ ω, ∫ x, f x ∂D ω ∂P)) := by
    refine tendsto_integral_of_L1' _
      (Eventually.of_forall fun k => hmart.integrable k) ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
      (fun _ => bot_le) fun k => ?_
    exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two
  refine tendsto_nhds_unique h ?_
  simp only [hmean]
  exact tendsto_const_nhds

theorem M04_properties_holds (h1 : M01_martingale) (h2 : M02_energy) : M04_properties := by
  intro χ hχ Ω _ P _ X F hI D hD
  have hfc : ∀ b k ω, IsFiniteMeasureOnCompacts (approxMeasure X b k ω) :=
    fun b k ω => M03_limit_finiteOnCompacts hI.scale b k ω
  have hgood : ∀ b, 1 ≤ b → ∀ᵐ ω ∂P, GoodMeasure (D b ω) := by
    intro b hb
    have hB := hD b hb
    have growth : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (D b ω) →
        ∃ (C : ℝ) (k : ℕ), ∀ R : ℝ, 1 ≤ R →
          D b ω (Metric.closedBall 0 R) ≤ ENNReal.ofReal (C * R ^ k) := by
      set V : ℝ := (volume (Metric.ball (0 : E4) 1)).toReal with hV
      have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
      set Y : ℕ → Ω → ℝ := fun j ω => ∫ x, M03_limit_cut (2 ^ j) x ∂D b ω with hY
      have hY0 : ∀ j ω, 0 ≤ Y j ω := fun j ω =>
        integral_nonneg fun x => M03_limit_cut_nonneg _ x
      have hYi : ∀ j, Integrable (Y j) P := fun j =>
        (hB.l2 _ (M03_limit_cut_cont _) (M03_limit_cut_supp _)).1.integrable one_le_two
      set c : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (((2 : ℝ) ^ (5 * j))⁻¹) with hc
      set T : ℕ → Ω → ℝ≥0∞ := fun j ω => ENNReal.ofReal (Y j ω) * c j with hT
      have hTm : ∀ j, AEMeasurable (T j) P := fun j =>
        (hYi j).aemeasurable.ennreal_ofReal.mul_const _
      have hEY : ∀ j, ∫ ω, Y j ω ∂P ≤ (b : ℝ) * (16 * (2 : ℝ) ^ (4 * j) * V) := by
        intro j
        rw [show ∫ ω, Y j ω ∂P = (b : ℝ) * ∫ x, M03_limit_cut (2 ^ j) x from
          M04_properties_mean h1 hχ hI hb hB _ (M03_limit_cut_cont _) (M03_limit_cut_supp _)]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        set r : ℝ := ((2 ^ j : ℕ) : ℝ) + 1 with hr
        have hr0 : 0 ≤ r := by positivity
        have e : ∫ x, M03_limit_cut (2 ^ j) x
            = ∫ x in Metric.closedBall (0 : E4) r, M03_limit_cut (2 ^ j) x := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
          rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
          exact M03_limit_cut_eq_zero hx.le
        have hvol : (volume (Metric.closedBall (0 : E4) r)).toReal = r ^ 4 * V := by
          rw [Measure.addHaar_closedBall volume (0 : E4) hr0, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (pow_nonneg hr0 _), finrank_euclideanSpace_fin]
        have h3 : ‖∫ x in Metric.closedBall (0 : E4) r, M03_limit_cut (2 ^ j) x‖
            ≤ 1 * volume.real (Metric.closedBall (0 : E4) r) :=
          norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top
            fun x _ => by
              rw [Real.norm_of_nonneg (M03_limit_cut_nonneg _ x)]
              exact M03_limit_cut_le_one _ x
        rw [one_mul, measureReal_def, hvol] at h3
        rw [e]
        refine (le_abs_self _).trans (h3.trans (mul_le_mul_of_nonneg_right ?_ hV0))
        have h4 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
        have h5 : r ≤ 2 * 2 ^ j := by
          rw [hr]
          push_cast
          linarith
        calc r ^ 4 ≤ (2 * 2 ^ j) ^ 4 := pow_le_pow_left₀ hr0 h5 4
          _ = 16 * (2 : ℝ) ^ (4 * j) := by
            rw [mul_pow, ← pow_mul, mul_comm j 4]
            norm_num
      have hET : ∀ j, ∫⁻ ω, T j ω ∂P
          ≤ ENNReal.ofReal ((b : ℝ) * 16 * V * (1 / 2) ^ j) := by
        intro j
        simp only [hT]
        rw [lintegral_mul_const' _ _ (by simp [hc]), ← ofReal_integral_eq_lintegral_ofReal (hYi j)
          (Eventually.of_forall (hY0 j)), hc, ← ENNReal.ofReal_mul (integral_nonneg (hY0 j))]
        refine ENNReal.ofReal_le_ofReal ?_
        refine (mul_le_mul_of_nonneg_right (hEY j) (by positivity)).trans (le_of_eq ?_)
        have : (2 : ℝ) ^ (5 * j) = 2 ^ (4 * j) * 2 ^ j := by
          rw [← pow_add]
          congr 1
          omega
        rw [this, one_div_pow]
        field_simp
      have hsum : ∫⁻ ω, ∑' j, T j ω ∂P ≠ ∞ := by
        rw [lintegral_tsum hTm]
        refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hET)
        exact (summable_geometric_two.mul_left ((b : ℝ) * 16 * V)).tsum_ofReal_ne_top
      filter_upwards [ae_lt_top' (AEMeasurable.tsum hTm) hsum] with ω hω hlf
      set S : ℝ := (∑' j, T j ω).toReal with hS
      have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
      have hYS : ∀ j, Y j ω ≤ S * 2 ^ (5 * j) := by
        intro j
        have h3 : (T j ω).toReal ≤ S := ENNReal.toReal_mono hω.ne (ENNReal.le_tsum (f :=
            fun j => T j ω) j)
        simp only [hT, hc] at h3
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hY0 j ω),
          ENNReal.toReal_ofReal (by positivity)] at h3
        rwa [← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h3
      refine ⟨32 * S, 5, fun R hR => ?_⟩
      obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near hR (one_lt_two (α := ℝ))
      set j := m + 1 with hj
      have hj2 : (2 : ℝ) ^ j ≤ 2 * R := by
        rw [hj, pow_succ']
        exact mul_le_mul_of_nonneg_left hm1 (by norm_num)
      have h3 : D b ω (Metric.closedBall 0 R) ≤ ENNReal.ofReal (Y j ω) := by
        have i : Integrable (M03_limit_cut (2 ^ j)) (D b ω) :=
          (M03_limit_cut_cont _).integrable_of_hasCompactSupport (M03_limit_cut_supp _)
        rw [hY, ofReal_integral_eq_lintegral_ofReal i
          (Eventually.of_forall (M03_limit_cut_nonneg _)),
          ← lintegral_indicator_one measurableSet_closedBall]
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ Metric.closedBall (0 : E4) R
        · rw [Set.indicator_of_mem hx]
          rw [Metric.mem_closedBall, dist_zero_right] at hx
          have : ‖x‖ ≤ ((2 ^ j : ℕ) : ℝ) := by
            push_cast
            exact hx.trans hm2.le
          simp [M03_limit_cut_eq_one this]
        · rw [Set.indicator_of_notMem hx]
          exact bot_le
      refine h3.trans (ENNReal.ofReal_le_ofReal ((hYS j).trans ?_))
      have h4 : (2 : ℝ) ^ (5 * j) ≤ 32 * R ^ 5 := by
        rw [mul_comm, pow_mul]
        refine (pow_le_pow_left₀ (by positivity) hj2 5).trans (le_of_eq ?_)
        rw [mul_pow]
        norm_num
      calc S * 2 ^ (5 * j) ≤ S * (32 * R ^ 5) := mul_le_mul_of_nonneg_left h4 hS0
        _ = 32 * S * R ^ 5 := by ring
    have energy : ∀ᵐ ω ∂P, ∀ n : ℕ,
        ∫⁻ x in Metric.closedBall (0 : E4) n, ∫⁻ y in Metric.closedBall (0 : E4) n,
          (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹ ∂D b ω ∂D b ω < ∞ ∨
          ¬ IsLocallyFiniteMeasure (D b ω) := by
      refine ae_all_iff.2 fun n => ?_
      set E : ℕ → Ω → ℝ≥0∞ := fun k ω =>
        ∫⁻ x in Metric.closedBall (0 : E4) ((n : ℝ) + 1),
          ∫⁻ y in Metric.closedBall (0 : E4) ((n : ℝ) + 1),
            (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹ ∂approxMeasure X b k ω ∂approxMeasure X b k ω with hE
      have hEm : ∀ k, Measurable (E k) := fun k =>
        M04_properties_energy_measurable hI.scale b k _
      obtain ⟨C, hC⟩ := h2 χ hχ Ω P X F hI b hb ((n : ℝ) + 1)
      have hfin : ∫⁻ ω, liminf (fun k => E k ω) atTop ∂P ≠ ∞ := by
        refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) ?_
        refine (lintegral_liminf_le hEm).trans ?_
        exact liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall hC))
      filter_upwards [ae_lt_top (Measurable.liminf hEm) hfin, hB.vague] with ω hω hv
      by_cases hlf : IsLocallyFiniteMeasure (D b ω)
      · exact Or.inl (lt_of_le_of_lt (M04_properties_lsc (fun k => approxMeasure X b k ω) (D b ω)
          (fun k => hfc b k ω) inferInstance hv n) hω)
      · exact Or.inr hlf
    filter_upwards [hB.locallyFinite, growth, energy] with ω hlf hg he
    refine ⟨hlf, hg hlf, fun R => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge R
    have hsub : Metric.closedBall (0 : E4) R ⊆ Metric.closedBall 0 n :=
      Metric.closedBall_subset_closedBall hn
    refine lt_of_le_of_lt ?_ ((he n).resolve_right (not_not_intro hlf))
    exact lintegral_mono' (Measure.restrict_mono hsub le_rfl) fun x =>
      lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
  refine ⟨hgood, fun b hb f hf hfs => M04_properties_mean h1 hχ hI hb (hD b hb) f hf hfs,
    ?_, ?_⟩
  · intro b b' hb hbb
    have hb' : 1 ≤ b' := hb.trans hbb
    filter_upwards [(hD b hb).vague, (hD b' hb').vague, (hD b hb).locallyFinite,
      (hD b' hb').locallyFinite] with ω v v' lf lf'
    have hstep : ∀ k, approxMeasure X b k ω ≤ approxMeasure X b' k ω := by
      intro k
      refine withDensity_mono (Eventually.of_forall fun x => ?_)
      refine Set.indicator_le' (fun y hy => ?_) (fun _ _ => bot_le) x
      have hy' : y ∈ {x : E4 | ∀ l : ℝ≥0, l ≤ k → X l x ω - 2 * (l : ℝ) ≤ b'} :=
        fun l hl => (hy l hl).trans (by exact_mod_cast hbb)
      rw [Set.indicator_of_mem hy']
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      have : (b : ℝ) ≤ b' := by exact_mod_cast hbb
      linarith
    have htest : ∀ f : E4 → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
        ∫ x, f x ∂D b ω ≤ ∫ x, f x ∂D b' ω := by
      intro f hf hfs hf0
      refine le_of_tendsto_of_tendsto' (v f hf hfs) (v' f hf hfs) fun k => ?_
      have := hfc b' k ω
      exact integral_mono_measure (hstep k) (Eventually.of_forall hf0)
        (hf.integrable_of_hasCompactSupport hfs)
    have hbopen : ∀ W : Set E4, IsOpen W → Bornology.IsBounded W → D b ω W ≤ D b' ω W := by
      intro W hW hWb
      obtain ⟨g, hg, hν⟩ := M03_limit_open hW hWb
      rw [hν (D b ω) inferInstance, hν (D b' ω) inferInstance]
      exact iSup_mono fun j => ENNReal.ofReal_le_ofReal
        (htest _ (hg j).1 (hg j).2.1 (hg j).2.2)
    have hopen : ∀ U : Set E4, IsOpen U → D b ω U ≤ D b' ω U := by
      intro U hU
      have hmono : Monotone fun n : ℕ => U ∩ Metric.ball (0 : E4) n := fun m n hmn =>
        Set.inter_subset_inter_right _ (Metric.ball_subset_ball (Nat.cast_le.2 hmn))
      have hun : ⋃ n : ℕ, U ∩ Metric.ball (0 : E4) n = U := by
        rw [← Set.inter_iUnion, Metric.iUnion_ball_nat, Set.inter_univ]
      rw [← hun, hmono.measure_iUnion, hmono.measure_iUnion]
      exact iSup_mono fun n => hbopen _ (hU.inter Metric.isOpen_ball)
        (Metric.isBounded_ball.subset Set.inter_subset_right)
    refine Measure.le_iff.2 fun s _ => ?_
    rw [s.measure_eq_iInf_isOpen (D b' ω)]
    exact le_iInf fun U => le_iInf fun hsU => le_iInf fun hU =>
      (measure_mono hsU).trans (hopen U hU)
  · intro b hb z f hf hfs
    have hB := hD b hb
    set g : E4 → ℝ := fun x => f (x - z) with hg
    have hgc : Continuous g := hf.comp (continuous_id.sub continuous_const)
    have hgs : HasCompactSupport g := hfs.comp_homeomorph (Homeomorph.subRight z)
    have m0 : AEMeasurable (fun ω => ∫ x, g x ∂D b ω) P :=
        (hB.l2 g hgc hgs).1.aestronglyMeasurable.aemeasurable
    have m1 : AEMeasurable (fun ω => ∫ x, f x ∂D b ω) P :=
        (hB.l2 f hf hfs).1.aestronglyMeasurable.aemeasurable
    have hstep := fun k => M04_properties_stationary_step hI.scale b k z f hf
    refine ⟨m0, m1, ?_⟩
    have hfm : ∀ Z : Ω → ℝ, AEMeasurable Z P → IsFiniteMeasure (P.map Z) := fun Z hZ =>
      ⟨by
        rw [Measure.map_apply_of_aemeasurable hZ MeasurableSet.univ]
        exact measure_lt_top P _⟩
    have := hfm _ m0
    have := hfm _ m1
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
    rw [integral_map m0 φ.continuous.aestronglyMeasurable,
      integral_map m1 φ.continuous.aestronglyMeasurable]
    have lim : ∀ (e : E4 → ℝ), Continuous e → HasCompactSupport e →
        (∀ k, AEMeasurable (fun ω => ∫ x, e x ∂approxMeasure X b k ω) P) →
        Tendsto (fun k => ∫ ω, φ (∫ x, e x ∂approxMeasure X b k ω) ∂P) atTop
          (𝓝 (∫ ω, φ (∫ x, e x ∂D b ω) ∂P)) := by
      intro e he hes hem
      refine tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖)
        (fun k => (φ.continuous.measurable.comp_aemeasurable (hem k)).aestronglyMeasurable)
        (integrable_const _)
        (fun k => Eventually.of_forall fun ω => φ.norm_coe_le_norm _) ?_
      filter_upwards [hB.vague] with ω hv
      exact (φ.continuous.tendsto _).comp (hv e he hes)
    have l0 := lim g hgc hgs fun k => (hstep k).aemeasurable_fst
    have l1 := lim f hf hfs fun k => (hstep k).aemeasurable_snd
    refine tendsto_nhds_unique (l0.congr fun k => ?_) l1
    exact ((hstep k).comp φ.continuous.measurable).integral_eq

end D4
