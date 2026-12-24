import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps
import PairedD1.LimitFamily.Basics

/-!
The average of the responses over nearby inputs is close in `L ^ 2` to the response at zero input
(l.620-624): fourth moments, the two one-sided bounds, equal means, interpolation.
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwMonotonicity ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- The bound for the fourth moment of a variable with an exponential tail beyond `C (1 + L)`. -/
noncomputable def P1_Average_tailBound (C L : ℝ) : ℝ :=
  (C * (1 + L)) ^ 4 + ∑' j : ℕ, (C * ((j : ℝ) + 2 + L)) ^ 4 * Real.exp (-((j : ℝ) + 1))

theorem P1_Average_tail_summable (C L : ℝ) :
    Summable fun j : ℕ => (C * ((j : ℝ) + 2 + L)) ^ 4 * Real.exp (-((j : ℝ) + 1)) := by
  have h : ∀ k : ℕ, Summable fun j : ℕ => (j : ℝ) ^ k * Real.exp (-((j : ℝ) + 1)) := by
    intro k
    have h1 := (Real.summable_pow_mul_exp_neg_nat_mul k one_pos).mul_right (Real.exp (-1))
    refine h1.congr fun j => ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have h2 := ((((h 4).mul_left (C ^ 4)).add ((h 3).mul_left (C ^ 4 * (4 * (2 + L))))).add
    ((h 2).mul_left (C ^ 4 * (6 * (2 + L) ^ 2)))).add
    (((h 1).mul_left (C ^ 4 * (4 * (2 + L) ^ 3))).add ((h 0).mul_left (C ^ 4 * (2 + L) ^ 4)))
  refine h2.congr fun j => ?_
  ring

theorem P1_Average_tailBound_nonneg (C L : ℝ) : 0 ≤ P1_Average_tailBound C L := by
  refine add_nonneg (by positivity) (tsum_nonneg fun j => ?_)
  exact mul_nonneg (by positivity) (Real.exp_pos _).le

/-- Fourth moment from the tail. -/
theorem P1_Average_tail_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω)
    (C L : ℝ) (hC : 0 < C) (hL : 0 ≤ L)
    (htail : ∀ t : ℝ, 1 ≤ t → μ {ω | C * (t + L) < f ω} ≤ ENNReal.ofReal (Real.exp (-t))) :
    ∫⁻ ω, ENNReal.ofReal (f ω ^ 4) ∂μ ≤ ENNReal.ofReal (P1_Average_tailBound C L) := by
  set S : ℕ → Set Ω := fun j => {ω | C * ((j : ℝ) + 1 + L) < f ω} with hS
  set b : ℕ → ℝ := fun j => (C * ((j : ℝ) + 2 + L)) ^ 4 with hb
  have hSm : ∀ j, MeasurableSet (S j) := fun j => measurableSet_lt measurable_const hf
  have hpt : ∀ ω, ENNReal.ofReal (f ω ^ 4) ≤ ENNReal.ofReal ((C * (1 + L)) ^ 4)
      + ∑' j, (S j).indicator (fun _ => ENNReal.ofReal (b j)) ω := by
    intro ω
    by_cases h1 : f ω ≤ C * (1 + L)
    · exact le_trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hf0 ω) h1 4)) le_self_add
    · have hex : ∃ n : ℕ, f ω ≤ C * ((n : ℝ) + 2 + L) := by
        obtain ⟨n, hn⟩ := exists_nat_ge (f ω / C)
        refine ⟨n, ?_⟩
        rw [div_le_iff₀ hC] at hn
        have : (n : ℝ) * C ≤ C * ((n : ℝ) + 2 + L) := by nlinarith
        exact hn.trans this
      obtain ⟨n, hn, hmin⟩ : ∃ n : ℕ, f ω ≤ C * ((n : ℝ) + 2 + L) ∧
          ∀ m < n, ¬ f ω ≤ C * ((m : ℝ) + 2 + L) := by
        classical
        exact ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
      have hmem : ω ∈ S n := by
        show C * ((n : ℝ) + 1 + L) < f ω
        cases n with
        | zero =>
          rw [Nat.cast_zero, zero_add]
          exact not_le.1 h1
        | succ m =>
          have h2 := not_le.1 (hmin m (Nat.lt_succ_self m))
          have e : ((m + 1 : ℕ) : ℝ) + 1 + L = (m : ℝ) + 2 + L := by push_cast; ring
          rw [e]
          exact h2
      refine le_trans ?_ (le_trans (ENNReal.le_tsum n) le_add_self)
      rw [Set.indicator_of_mem hmem]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hf0 ω) hn 4)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const,
    lintegral_tsum (fun j => (measurable_const.indicator (hSm j)).aemeasurable),
    lintegral_const, measure_univ, mul_one]
  have hterm : ∀ j : ℕ, ∫⁻ ω, (S j).indicator (fun _ => ENNReal.ofReal (b j)) ω ∂μ
      ≤ ENNReal.ofReal (b j * Real.exp (-((j : ℝ) + 1))) := by
    intro j
    rw [lintegral_indicator_const (hSm j), ENNReal.ofReal_mul (by positivity)]
    have h := htail ((j : ℝ) + 1) (by have := Nat.cast_nonneg (α := ℝ) j; linarith)
    gcongr
  refine (add_le_add le_rfl (ENNReal.tsum_le_tsum hterm)).trans ?_
  have hnn : ∀ j : ℕ, 0 ≤ b j * Real.exp (-((j : ℝ) + 1)) := fun j =>
    mul_nonneg (by positivity) (Real.exp_pos _).le
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn (P1_Average_tail_summable C L),
    ← ENNReal.ofReal_add (by positivity) (tsum_nonneg hnn)]
  exact le_rfl

/-- A nonnegative function with a finite bound of its lower integral. -/
theorem P1_Average_int {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ)
    (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) (M : ℝ) (hM : 0 ≤ M)
    (h : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal M) :
    Integrable f μ ∧ ∫ ω, f ω ∂μ ≤ M := by
  have h0 : 0 ≤ᵐ[μ] f := Eventually.of_forall hf0
  have hi : Integrable f μ := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal h0]
    exact lt_of_le_of_lt h ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 hf.aestronglyMeasurable]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_ofReal hM] at this

/-- The interpolation: two one-sided bounds off a small set, equal means and fourth moments. -/
theorem P1_Average_core {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y Xs : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y) (hXs : Measurable Xs) (M : ℝ)
    (iX : Integrable (fun ω => X ω ^ 4) μ) (iY : Integrable (fun ω => Y ω ^ 4) μ)
    (iXs : Integrable (fun ω => Xs ω ^ 4) μ) (bX : ∫ ω, X ω ^ 4 ∂μ ≤ M)
    (bY : ∫ ω, Y ω ^ 4 ∂μ ≤ M) (bXs : ∫ ω, Xs ω ^ 4 ∂μ ≤ M) (hmean : ∫ ω, Xs ω ∂μ = ∫ ω, X ω ∂μ)
    (E : Set Ω) (p e s l : ℝ) (hE : μ E ≤ ENNReal.ofReal p) (hp : 0 ≤ p) (he : 0 ≤ e)
    (hs : 0 < s) (hl : 0 < l) (h : ∀ ω ∉ E, Xs ω - e ≤ Y ω ∧ Y ω ≤ X ω + e) :
    ∫ ω, (Y ω - X ω) ^ 2 ∂μ ≤ 3 * l * (e + s * p + (1 + 16 * M) / s) + 16 * M / l ^ 2 := by
  -- powers up to the fourth are integrable
  have ileft : ∀ (U : Ω → ℝ), Measurable U → Integrable (fun ω => U ω ^ 4) μ → Integrable U μ := by
    intro U hU iU
    refine Integrable.mono' ((integrable_const 1).add iU) hU.aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    show ‖U ω‖ ≤ 1 + U ω ^ 4
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (U ω ^ 2 - 1), sq_nonneg (U ω - 1), sq_nonneg (U ω + 1)]
  have hfour : ∀ a b : ℝ, (a - b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
    intro a b
    have h1 : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
    have h2 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by
      nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
    have h3 := pow_le_pow_left₀ (sq_nonneg (a - b)) h1 2
    have e1 : (a - b) ^ 4 = ((a - b) ^ 2) ^ 2 := by ring
    nlinarith
  have idiff : ∀ (U V : Ω → ℝ), Measurable U → Measurable V →
      Integrable (fun ω => U ω ^ 4) μ → Integrable (fun ω => V ω ^ 4) μ →
      ∫ ω, U ω ^ 4 ∂μ ≤ M → ∫ ω, V ω ^ 4 ∂μ ≤ M →
      Integrable (fun ω => (U ω - V ω) ^ 4) μ ∧ ∫ ω, (U ω - V ω) ^ 4 ∂μ ≤ 16 * M := by
    intro U V hU hV iU iV bU bV
    have ib : Integrable (fun ω => 8 * (U ω ^ 4 + V ω ^ 4)) μ := (iU.add iV).const_mul 8
    have i1 : Integrable (fun ω => (U ω - V ω) ^ 4) μ := by
      refine Integrable.mono' ib ((hU.sub hV).pow_const 4).aestronglyMeasurable
        (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact hfour _ _
    refine ⟨i1, ?_⟩
    refine (integral_mono i1 ib fun ω => hfour _ _).trans ?_
    rw [integral_const_mul, integral_add iU iV]
    linarith
  obtain ⟨i4, b4⟩ := idiff Y X hY hX iY iX bY bX
  obtain ⟨i4', b4'⟩ := idiff Xs Y hXs hY iXs iY bXs bY
  have iXi := ileft X hX iX
  have iYi := ileft Y hY iY
  have iXsi := ileft Xs hXs iXs
  -- one positive part
  have hpos : ∀ (U V : Ω → ℝ), Integrable U μ → Integrable V μ →
      Integrable (fun ω => (U ω - V ω) ^ 4) μ → Measurable U → Measurable V →
      ∫ ω, (U ω - V ω) ^ 4 ∂μ ≤ 16 * M → (∀ ω ∉ E, U ω - V ω ≤ e) →
      ∫ ω, max (U ω - V ω) 0 ∂μ ≤ e + s * p + (1 + 16 * M) / s := by
    intro U V iU iV i4U hU hV b4U hout
    set E' := toMeasurable μ E with hE'
    have hE'm : MeasurableSet E' := measurableSet_toMeasurable _ _
    have hE'p : μ.real E' ≤ p := by
      have : μ E' ≤ ENNReal.ofReal p := by rw [hE', measure_toMeasurable]; exact hE
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top this
      rwa [ENNReal.toReal_ofReal hp] at this
    have iI : Integrable (E'.indicator fun _ => s) μ := (integrable_const s).indicator hE'm
    have i2 : Integrable (fun ω => (U ω - V ω) ^ 2) μ := by
      refine Integrable.mono' ((integrable_const 1).add i4U)
        ((hU.sub hV).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      show ‖(U ω - V ω) ^ 2‖ ≤ 1 + (U ω - V ω) ^ 4
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg ((U ω - V ω) ^ 2 - 1), sq_nonneg (U ω - V ω)]
    have b2 : ∫ ω, (U ω - V ω) ^ 2 ∂μ ≤ 1 + 16 * M := by
      refine (integral_mono i2 ((integrable_const 1).add i4U) fun ω => ?_).trans ?_
      · show (U ω - V ω) ^ 2 ≤ 1 + (U ω - V ω) ^ 4
        nlinarith [sq_nonneg ((U ω - V ω) ^ 2 - 1), sq_nonneg (U ω - V ω)]
      · rw [integral_add' (integrable_const 1) i4U, integral_const, probReal_univ, one_smul]
        linarith
    have ipos : Integrable (fun ω => max (U ω - V ω) 0) μ := (iU.sub iV).pos_part
    have ib : Integrable (fun ω => e + E'.indicator (fun _ => s) ω + (U ω - V ω) ^ 2 / s) μ :=
      ((integrable_const e).add iI).add (i2.div_const s)
    have hpt : ∀ ω, max (U ω - V ω) 0
        ≤ e + E'.indicator (fun _ => s) ω + (U ω - V ω) ^ 2 / s := by
      intro ω
      have hsq : 0 ≤ (U ω - V ω) ^ 2 / s := by positivity
      by_cases hω : ω ∈ E'
      · rw [Set.indicator_of_mem hω]
        refine max_le ?_ (by linarith)
        have h1 : U ω - V ω ≤ s + (U ω - V ω) ^ 2 / s := by
          have h2 : U ω - V ω - s ≤ (U ω - V ω) ^ 2 / s := by
            rw [le_div_iff₀ hs]
            nlinarith [sq_nonneg (U ω - V ω - s), sq_nonneg (U ω - V ω), sq_nonneg s]
          linarith
        linarith
      · rw [Set.indicator_of_notMem hω, add_zero]
        have h1 := hout ω fun h => hω (subset_toMeasurable _ _ h)
        exact max_le (by linarith) (by linarith)
    refine (integral_mono ipos ib hpt).trans ?_
    have i01 : Integrable (fun ω => e + E'.indicator (fun _ => s) ω) μ := (integrable_const e).add iI
    rw [integral_add i01 (i2.div_const s), integral_add (integrable_const e) iI,
      integral_const, probReal_univ, one_smul, integral_indicator_const s hE'm, smul_eq_mul,
      integral_div]
    have h1 : μ.real E' * s ≤ s * p := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hE'p hs.le
    have h2 : (∫ ω, (U ω - V ω) ^ 2 ∂μ) / s ≤ (1 + 16 * M) / s :=
      div_le_div_of_nonneg_right b2 hs.le
    linarith
  have h1 := hpos Y X iYi iXi i4 hY hX b4 (fun ω hω => by have := (h ω hω).2; linarith)
  have h2 := hpos Xs Y iXsi iYi i4' hXs hY b4' (fun ω hω => by have := (h ω hω).1; linarith)
  -- the absolute value
  have iZ : Integrable (fun ω => Y ω - X ω) μ := iYi.sub iXi
  have iZa : Integrable (fun ω => |Y ω - X ω|) μ := iZ.abs
  have ip1 : Integrable (fun ω => max (Y ω - X ω) 0) μ := iZ.pos_part
  have ip2 : Integrable (fun ω => max (Xs ω - Y ω) 0) μ := (iXsi.sub iYi).pos_part
  have habs : ∫ ω, |Y ω - X ω| ∂μ ≤ 3 * (e + s * p + (1 + 16 * M) / s) := by
    have e1 : (fun ω => |Y ω - X ω|) = fun ω => 2 * max (Y ω - X ω) 0 - (Y ω - X ω) := by
      funext ω
      rcases le_total 0 (Y ω - X ω) with h0 | h0
      · rw [abs_of_nonneg h0, max_eq_left h0]; ring
      · rw [abs_of_nonpos h0, max_eq_right h0]; ring
    have e2 : -∫ ω, (Y ω - X ω) ∂μ = ∫ ω, (Xs ω - Y ω) ∂μ := by
      rw [integral_sub iYi iXi, integral_sub iXsi iYi, hmean]
      ring
    have h3 : ∫ ω, (Xs ω - Y ω) ∂μ ≤ ∫ ω, max (Xs ω - Y ω) 0 ∂μ :=
      integral_mono (iXsi.sub iYi) ip2 fun ω => le_max_left _ _
    have i2p : Integrable (fun ω => 2 * max (Y ω - X ω) 0) μ := ip1.const_mul 2
    rw [e1, integral_sub i2p iZ, integral_const_mul]
    linarith
  -- interpolation
  have hint : ∀ z : ℝ, z ^ 2 ≤ l * |z| + z ^ 4 / l ^ 2 := by
    intro z
    have hz4 : 0 ≤ z ^ 4 / l ^ 2 := by positivity
    rcases le_total |z| l with hz | hz
    · have : z ^ 2 ≤ l * |z| := by
        rw [← sq_abs, sq]
        exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
      linarith
    · have : z ^ 2 ≤ z ^ 4 / l ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : l ^ 2 ≤ z ^ 2 := by
          rw [← sq_abs z]
          exact pow_le_pow_left₀ hl.le hz 2
        have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg z)
        have e4 : z ^ 4 = z ^ 2 * z ^ 2 := by ring
        linarith
      have h0 : 0 ≤ l * |z| := mul_nonneg hl.le (abs_nonneg _)
      linarith
  have i2 : Integrable (fun ω => (Y ω - X ω) ^ 2) μ := by
    refine Integrable.mono' ((integrable_const 1).add i4)
      ((hY.sub hX).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    show ‖(Y ω - X ω) ^ 2‖ ≤ 1 + (Y ω - X ω) ^ 4
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg ((Y ω - X ω) ^ 2 - 1), sq_nonneg (Y ω - X ω)]
  have ia : Integrable (fun ω => l * |Y ω - X ω|) μ := iZa.const_mul l
  have ib : Integrable (fun ω => (Y ω - X ω) ^ 4 / l ^ 2) μ := i4.div_const _
  refine (integral_mono i2 (ia.add ib) fun ω => hint _).trans ?_
  rw [integral_add' ia ib, integral_const_mul, integral_div]
  have h5 := mul_le_mul_of_nonneg_left habs hl.le
  have h6 : (∫ ω, (Y ω - X ω) ^ 4 ∂μ) / l ^ 2 ≤ 16 * M / l ^ 2 :=
    div_le_div_of_nonneg_right b4 (sq_nonneg _)
  linarith [show l * (3 * (e + s * p + (1 + 16 * M) / s))
    = 3 * l * (e + s * p + (1 + 16 * M) / s) by ring]

/-- The error and the probability of the sandwich tend to zero with `δ`. -/
theorem P1_Average_small (β C l s : ℝ) (hβ : 0 < β) :
    Tendsto (fun δ : ℝ => 3 * l * (C * (δ * (⌈δ ^ (-(1 / 2 : ℝ))⌉ : ℝ)
        + (⌈δ ^ (-(1 / 2 : ℝ))⌉ : ℝ) ^ (-β) * Real.log (2 + (⌈δ ^ (-(1 / 2 : ℝ))⌉ : ℝ)))
        + s * (C * (2 + (⌈δ ^ (-(1 / 2 : ℝ))⌉ : ℝ)) ^ (-10 : ℝ))))
      (𝓝[>] 0) (𝓝 0) := by
  set K : ℝ → ℝ := fun δ => (⌈δ ^ (-(1 / 2 : ℝ))⌉ : ℝ) with hK
  have hKtop : Tendsto K (𝓝[>] 0) atTop :=
    tendsto_atTop_mono (fun δ => Int.le_ceil _)
      (tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-(1 / 2 : ℝ)) < 0))
  have h1 : Tendsto (fun δ => δ * K δ) (𝓝[>] 0) (𝓝 0) := by
    have hup : Tendsto (fun δ : ℝ => δ ^ (1 / 2 : ℝ) + δ) (𝓝[>] 0) (𝓝 0) := by
      have ha : Tendsto (fun δ : ℝ => δ ^ (1 / 2 : ℝ) + δ) (𝓝 0) (𝓝 0) := by
        have hc : Continuous (fun δ : ℝ => δ ^ (1 / 2 : ℝ) + δ) :=
          (Real.continuous_rpow_const (by norm_num)).add continuous_id
        have := hc.tendsto 0
        rwa [Real.zero_rpow (by norm_num), zero_add] at this
      exact ha.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ0 : (0 : ℝ) < δ := hδ
      have : 0 ≤ K δ := (Real.rpow_nonneg hδ0.le _).trans (Int.le_ceil _)
      exact mul_nonneg hδ0.le this
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ0 : (0 : ℝ) < δ := hδ
      have hc : K δ ≤ δ ^ (-(1 / 2 : ℝ)) + 1 := (Int.ceil_lt_add_one _).le
      have hm := mul_le_mul_of_nonneg_left hc hδ0.le
      have e : δ * δ ^ (-(1 / 2 : ℝ)) = δ ^ (1 / 2 : ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one δ]
        rw [← Real.rpow_add hδ0]
        norm_num
      rw [mul_add, e, mul_one] at hm
      exact hm
  have h2 : Tendsto (fun x : ℝ => x ^ (-β) * Real.log (2 + x)) atTop (𝓝 0) := by
    have ha := (tendsto_rpow_neg_atTop hβ).const_mul (Real.log 3)
    have hb := (isLittleO_log_rpow_atTop hβ).tendsto_div_nhds_zero
    have hup := ha.add hb
    rw [mul_zero, add_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg (by linarith))
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : (0 : ℝ) < x := by linarith
      have hl3 : Real.log (2 + x) ≤ Real.log 3 + Real.log x := by
        rw [← Real.log_mul (by norm_num) hx0.ne']
        exact Real.log_le_log (by linarith) (by linarith)
      have hm := mul_le_mul_of_nonneg_left hl3 (Real.rpow_nonneg hx0.le (-β))
      have e : x ^ (-β) * Real.log x = Real.log x / x ^ β := by
        rw [Real.rpow_neg hx0.le, div_eq_inv_mul]
      rw [mul_add, e, mul_comm (x ^ (-β)) (Real.log 3)] at hm
      exact hm
  have h3 : Tendsto (fun x : ℝ => (2 + x) ^ (-10 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 10)).comp
      (tendsto_atTop_add_const_left _ 2 tendsto_id)
  have h := (((h1.add (h2.comp hKtop)).const_mul C).add
    (((h3.comp hKtop).const_mul C).const_mul s)).const_mul (3 * l)
  simp only [add_zero, mul_zero] at h
  exact h

set_option maxHeartbeats 1000000 in
theorem P1_Average_holds (𝓜 : Set Model) : P1_Average 𝓜 := by
  intro _hSol _hPin hMeas _hZero _hShiftId hShiftLaw hUnif hSand
    lam hlam β hβ hβ1 ε hε
  obtain ⟨C, hC0, hSandD⟩ := hSand lam hlam β hβ hβ1
  obtain ⟨C1, hC10, hU⟩ := hUnif lam hlam β hβ hβ1
  obtain ⟨AU, hAU1, hUA⟩ := hU 1 le_rfl
  have hlog3 : 0 ≤ Real.log (2 + 1) := Real.log_nonneg (by norm_num)
  obtain ⟨Mt, hMt⟩ : ∃ Mt : ℝ, Mt = P1_Average_tailBound C1 (Real.log (2 + 1)) := ⟨_, rfl⟩
  have hMt0 : 0 ≤ Mt := by rw [hMt]; exact P1_Average_tailBound_nonneg _ _
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 8 * (1 + Mt) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; linarith
  have hε2 : 0 < ε ^ 2 := by positivity
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 1 + 64 * M / ε ^ 2 := ⟨_, rfl⟩
  have hl1 : 1 ≤ l := by
    rw [hl]; exact le_add_of_nonneg_right (div_nonneg (by linarith) hε2.le)
  have hl0 : 0 < l := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 + 12 * l * (1 + 16 * M) / ε ^ 2 := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by
    rw [hs]
    exact le_add_of_nonneg_right
      (div_nonneg (mul_nonneg (by linarith) (by linarith)) hε2.le)
  have hs0 : 0 < s := by linarith
  have hterm1 : 16 * M / l ^ 2 ≤ ε ^ 2 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 64 * M / ε ^ 2 ≤ l := by rw [hl]; linarith
    rw [div_le_iff₀ hε2] at h1
    have h2 : l ≤ l ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hε2.le
    linarith
  have hterm2 : 3 * l * ((1 + 16 * M) / s) ≤ ε ^ 2 / 4 := by
    rw [mul_div_assoc', div_le_iff₀ hs0]
    have h1 : 12 * l * (1 + 16 * M) / ε ^ 2 ≤ s := by rw [hs]; linarith
    rw [div_le_iff₀ hε2] at h1
    linarith
  -- the choice of `δ`
  have hsmall := (P1_Average_small β C l s (by linarith)).eventually_le_const
    (show (0 : ℝ) < ε ^ 2 / 2 by positivity)
  obtain ⟨δ1, hδ1, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hsmall
  refine ⟨min δ1 (1 / 8), lt_min hδ1 (by norm_num), ?_⟩
  intro δ hδ hδle
  have hδ8 : δ ≤ 1 / 8 := hδle.trans (min_le_right _ _)
  have hg : _ ≤ ε ^ 2 / 2 := hsub ⟨hδ, hδle.trans (min_le_left _ _)⟩
  obtain ⟨AS, NS, hS⟩ := hSandD δ hδ (by linarith)
  refine ⟨max AS AU, max NS 1, ?_⟩
  intro A hA N hN hRec
  have hAS : AS ≤ A := (le_max_left _ _).trans hA
  have hAU : AU ≤ A := (le_max_right _ _).trans hA
  have hA1 : 1 ≤ A := hAU1.trans hAU
  have hNS : NS ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = Qs β A N := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by
    rw [hQ]
    exact mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = bigD (Qs β A) N := ⟨_, rfl⟩
  have hDQ : D = ((N : ℝ) + 1) * Q := by rw [hD, hQ]; rfl
  have hD0 : 0 < D := by rw [hDQ]; positivity
  obtain ⟨W, hW⟩ : ∃ W : ℕ, W = ⌊δ * D⌋₊ := ⟨_, rfl⟩
  have hWle : (W : ℝ) ≤ δ * D := by rw [hW]; exact Nat.floor_le (by positivity)
  have hδD : δ * D ≤ D := by
    have := mul_le_mul_of_nonneg_right (show δ ≤ 1 by linarith) hD0.le
    linarith
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = ⌈2 * δ * D⌉ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : LineEnv → LineEnv, T = shiftEnv 0 0 0 N d 0 := ⟨_, rfl⟩
  have hTmp : MeasurePreserving T (lawLeft lam) (lawLeft lam) := by
    rw [hT]; exact (hShiftLaw lam hlam 0 0 0 N d 0).2
  have hbad := hS A hAS N hNS hRec
  simp only [← hD, ← hQ, ← hd, ← hW, ← hT] at hbad hg ⊢
  obtain ⟨E, hE⟩ : ∃ E : Set LineEnv, E = {ω | ¬ (((respS 0 (T ω) 0 N 0 0).1
        - C * (δ * (⌈δ ^ (-(1 / 2 : ℝ))⌉ : ℝ) + (⌈δ ^ (-(1 / 2 : ℝ))⌉ : ℝ) ^ (-β)
            * Real.log (2 + (⌈δ ^ (-(1 / 2 : ℝ))⌉ : ℝ))) * Q ≤ (avgS 0 ω N W).1 ∧
        (avgS 0 ω N W).1 ≤ (respS 0 ω 0 N 0 0).1
          + C * (δ * (⌈δ ^ (-(1 / 2 : ℝ))⌉ : ℝ) + (⌈δ ^ (-(1 / 2 : ℝ))⌉ : ℝ) ^ (-β)
            * Real.log (2 + (⌈δ ^ (-(1 / 2 : ℝ))⌉ : ℝ))) * Q) ∧
      ((respS 0 (T ω) 0 N 0 0).2
        - C * (δ * (⌈δ ^ (-(1 / 2 : ℝ))⌉ : ℝ) + (⌈δ ^ (-(1 / 2 : ℝ))⌉ : ℝ) ^ (-β)
            * Real.log (2 + (⌈δ ^ (-(1 / 2 : ℝ))⌉ : ℝ))) * Q ≤ (avgS 0 ω N W).2 ∧
        (avgS 0 ω N W).2 ≤ (respS 0 ω 0 N 0 0).2
          + C * (δ * (⌈δ ^ (-(1 / 2 : ℝ))⌉ : ℝ) + (⌈δ ^ (-(1 / 2 : ℝ))⌉ : ℝ) ^ (-β)
            * Real.log (2 + (⌈δ ^ (-(1 / 2 : ℝ))⌉ : ℝ))) * Q))} := ⟨_, rfl⟩
  rw [← hE] at hbad
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (⌈δ ^ (-(1 / 2 : ℝ))⌉ : ℝ) := ⟨_, rfl⟩
  simp only [← hK] at hE hbad hg
  have hK0 : 0 ≤ K := by
    rw [hK]; exact (Real.rpow_nonneg hδ.le _).trans (Int.le_ceil _)
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = C * (δ * K + K ^ (-β) * Real.log (2 + K)) := ⟨_, rfl⟩
  simp only [← he] at hE hg
  have he0 : 0 ≤ e := by
    have hlog : 0 ≤ Real.log (2 + K) := Real.log_nonneg (by linarith)
    rw [he]
    exact mul_nonneg hC0.le (add_nonneg (mul_nonneg hδ.le hK0)
      (mul_nonneg (Real.rpow_nonneg hK0 _) hlog))
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = C * (2 + K) ^ (-10 : ℝ) := ⟨_, rfl⟩
  simp only [← hp] at hbad hg
  have hp0 : 0 ≤ p := by
    rw [hp]; exact mul_nonneg hC0.le (Real.rpow_nonneg (by linarith) _)
  -- one of the two responses
  have hside : ∀ (sel : ℝ × ℝ → ℝ), Measurable sel → ∀ m : ℝ,
      (∀ ω (a c : ℤ), |sel (respS 0 ω 0 N a c) - m|
        ≤ |(a : ℝ) - c| / (N + 1) + errS lam ω 0 N a c) →
      (∀ ω, sel (avgS 0 ω N W) = (∑ a ∈ Finset.range (W + 1), ∑ c ∈ Finset.range (W + 1),
        sel (respS 0 ω 0 N a c)) / ((W : ℝ) + 1) ^ 2) →
      (∀ ω ∉ E, sel (respS 0 (T ω) 0 N 0 0) - e * Q ≤ sel (avgS 0 ω N W) ∧
        sel (avgS 0 ω N W) ≤ sel (respS 0 ω 0 N 0 0) + e * Q) →
      (∫ ω, sel (respS 0 ω 0 N 0 0) ∂lawLeft lam = m) →
      ∫ ω, (sel (avgS 0 ω N W) - sel (respS 0 ω 0 N 0 0)) ^ 2 ∂lawLeft lam ≤ (ε * Q) ^ 2 := by
    intro sel hsel m herr havg hsand _hm
    have hresp : ∀ a c : ℤ, Measurable fun ω => respS 0 ω 0 N a c := fun a c =>
      (hMeas 0 0 N a c).2.2
    have herrm : ∀ a c : ℤ, Measurable fun ω => errS lam ω 0 N a c := by
      intro a c
      have h1 := (hresp a c).fst
      have h2 := (hresp a c).snd
      unfold errS bigger residS
      exact ((continuous_abs.measurable.comp ((h1.sub_const _).sub_const _)).max
        (continuous_abs.measurable.comp ((h2.sub_const _).sub_const _)))
    have herr0 : ∀ ω (a c : ℤ), 0 ≤ errS lam ω 0 N a c := fun ω a c =>
      (abs_nonneg _).trans (le_max_left _ _)
    set z : ℕ × ℕ → LineEnv → ℝ := fun q ω => (sel (respS 0 ω 0 N q.1 q.2) - m) / Q with hz
    have hzm : ∀ q, Measurable (z q) := fun q =>
      ((hsel.comp (hresp _ _)).sub_const _).div_const _
    set grid : Finset (ℕ × ℕ) := Finset.range (W + 1) ×ˢ Finset.range (W + 1) with hgrid
    -- the fourth moment at one input
    have hz4 : ∀ q ∈ grid, Integrable (fun ω => z q ω ^ 4) (lawLeft lam) ∧
        ∫ ω, z q ω ^ 4 ∂lawLeft lam ≤ M := by
      intro q hq
      rw [hgrid, Finset.mem_product] at hq
      have haW : ((q.1 : ℤ) : ℝ) ≤ W := by
        have : q.1 ≤ W := Nat.lt_succ_iff.1 (Finset.mem_range.1 hq.1)
        exact_mod_cast this
      have hcW : ((q.2 : ℤ) : ℝ) ≤ W := by
        have : q.2 ≤ W := Nat.lt_succ_iff.1 (Finset.mem_range.1 hq.2)
        exact_mod_cast this
      have ha0 : (0 : ℝ) ≤ ((q.1 : ℤ) : ℝ) := by positivity
      have hc0 : (0 : ℝ) ≤ ((q.2 : ℤ) : ℝ) := by positivity
      set f : LineEnv → ℝ := fun ω => errS lam ω 0 N q.1 q.2 / Q with hf
      have hfm : Measurable f := (herrm _ _).div_const _
      have hf0 : ∀ ω, 0 ≤ f ω := fun ω => div_nonneg (herr0 _ _ _) hQ0.le
      have htail : ∀ t : ℝ, 1 ≤ t → lawLeft lam {ω | C1 * (t + Real.log (2 + 1)) < f ω}
          ≤ ENNReal.ofReal (Real.exp (-t)) := by
        intro t ht
        have hr : (0 : ℝ) ≤ (N : ℝ) ^ 2 + t * bigD (Qs β A) N := by
          rw [← hD]
          exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) hD0.le)
        have h0 : |((0 : ℝ × ℝ)).1| ≤ 1 * ((N : ℝ) ^ 2 + t * bigD (Qs β A) N) := by
          simpa using hr
        have h0' : |((0 : ℝ × ℝ)).2| ≤ 1 * ((N : ℝ) ^ 2 + t * bigD (Qs β A) N) := by
          simpa using hr
        refine le_trans (measure_mono fun ω hω => ?_)
          (hUA A hAU N hRec.1 N hN1 le_rfl t 0 ht h0 h0')
        have hDt : (W : ℝ) ≤ 1 * t * bigD (Qs β A) N := by
          rw [one_mul, ← hD]
          have := mul_le_mul_of_nonneg_right ht hD0.le
          linarith
        refine ⟨q.1, q.2, ?_, ?_, ?_⟩
        · rw [Prod.fst_zero, sub_zero, abs_of_nonneg ha0]; exact haW.trans hDt
        · rw [Prod.snd_zero, sub_zero, abs_of_nonneg hc0]; exact hcW.trans hDt
        · have h1 : C1 * (t + Real.log (2 + 1)) < errS lam ω 0 N q.1 q.2 / Q := hω
          rw [lt_div_iff₀ hQ0] at h1
          rw [← hQ]
          exact h1
      have h4 := P1_Average_tail_moment (lawLeft lam) f hfm hf0 C1 (Real.log (2 + 1)) hC10
        hlog3 htail
      rw [← hMt] at h4
      obtain ⟨if4, bf4⟩ := P1_Average_int (lawLeft lam) (fun ω => f ω ^ 4) (hfm.pow_const 4)
        (fun ω => pow_nonneg (hf0 ω) 4) Mt hMt0 h4
      have hpt : ∀ ω, z q ω ^ 4 ≤ 8 * (1 + f ω ^ 4) := by
        intro ω
        have h1 : |z q ω| ≤ 1 + f ω := by
          have h2 := herr ω q.1 q.2
          have h3 : |((q.1 : ℤ) : ℝ) - ((q.2 : ℤ) : ℝ)| ≤ δ * D := by
            rw [abs_le]
            constructor <;> linarith
          have h4' : |((q.1 : ℤ) : ℝ) - ((q.2 : ℤ) : ℝ)| / ((N : ℝ) + 1) ≤ Q := by
            rw [div_le_iff₀ (by positivity)]
            have : Q * ((N : ℝ) + 1) = D := by rw [hDQ]; ring
            rw [this]
            exact h3.trans hδD
          have h5 : |sel (respS 0 ω 0 N q.1 q.2) - m| ≤ Q + errS lam ω 0 N q.1 q.2 := by
            refine h2.trans ?_
            linarith
          have e1 : |z q ω| = |sel (respS 0 ω 0 N q.1 q.2) - m| / Q := by
            simp only [hz, abs_div, abs_of_pos hQ0]
          have e2 : 1 + f ω = (Q + errS lam ω 0 N q.1 q.2) / Q := by
            rw [hf, add_div, div_self hQ0.ne']
          rw [e1, e2]
          exact div_le_div_of_nonneg_right h5 hQ0.le
        have h6 : z q ω ^ 4 ≤ (1 + f ω) ^ 4 := by
          have := pow_le_pow_left₀ (abs_nonneg (z q ω)) h1 4
          rwa [Even.pow_abs (by decide)] at this
        have h7 : (1 + f ω) ^ 4 ≤ 8 * (1 + f ω ^ 4) := by
          have a1 : (1 + f ω) ^ 2 ≤ 2 * (1 + f ω ^ 2) := by nlinarith [sq_nonneg (f ω - 1)]
          have a2 : (1 + f ω ^ 2) ^ 2 ≤ 2 * (1 + f ω ^ 4) := by
            nlinarith [sq_nonneg (f ω ^ 2 - 1)]
          have a3 := pow_le_pow_left₀ (sq_nonneg (1 + f ω)) a1 2
          have e3 : (1 + f ω) ^ 4 = ((1 + f ω) ^ 2) ^ 2 := by ring
          nlinarith
        exact h6.trans h7
      have ib : Integrable (fun ω => 8 * (1 + f ω ^ 4)) (lawLeft lam) :=
        ((integrable_const 1).add if4).const_mul 8
      have iz : Integrable (fun ω => z q ω ^ 4) (lawLeft lam) := by
        refine Integrable.mono' ib ((hzm q).pow_const 4).aestronglyMeasurable
          (Eventually.of_forall fun ω => ?_)
        rw [Real.norm_of_nonneg (Even.pow_nonneg (by decide) _)]
        exact hpt ω
      refine ⟨iz, (integral_mono iz ib hpt).trans ?_⟩
      rw [integral_const_mul, integral_add (integrable_const 1) if4, integral_const,
        probReal_univ, one_smul, hM]
      linarith
    -- the average
    set w : ℝ := 1 / ((W : ℝ) + 1) ^ 2 with hw
    have hw0 : 0 ≤ w := by positivity
    have hwsum : ∑ _q ∈ grid, w = 1 := by
      rw [Finset.sum_const, hgrid, Finset.card_product, Finset.card_range, nsmul_eq_mul, hw]
      push_cast
      field_simp
    set Y : LineEnv → ℝ := fun ω => ∑ q ∈ grid, w * z q ω with hY
    have hYeq : ∀ ω, Y ω = (sel (avgS 0 ω N W) - m) / Q := by
      intro ω
      have h1 : ∑ q ∈ grid, w * sel (respS 0 ω 0 N q.1 q.2) = sel (avgS 0 ω N W) := by
        rw [havg, ← Finset.mul_sum, hgrid, Finset.sum_product, hw, one_div_mul_eq_div]
      have h2 : Y ω = (∑ q ∈ grid, w * sel (respS 0 ω 0 N q.1 q.2) - (∑ _q ∈ grid, w) * m) / Q := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [hz]
        ring
      rw [h2, h1, hwsum, one_mul]
    have hYm : Measurable Y := by
      refine Finset.measurable_sum _ fun q _ => ?_
      exact (hzm q).const_mul w
    have hY4pt : ∀ ω, Y ω ^ 4 ≤ ∑ q ∈ grid, w * z q ω ^ 4 := by
      intro ω
      have h1 : |Y ω| ≤ ∑ q ∈ grid, w * |z q ω| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun q _ => ?_))
        rw [abs_mul, abs_of_nonneg hw0]
      have h2 := Real.pow_arith_mean_le_arith_mean_pow grid (fun _ => w) (fun q => |z q ω|)
        (fun _ _ => hw0) hwsum (fun q _ => abs_nonneg _) 4
      have h3 := (pow_le_pow_left₀ (abs_nonneg (Y ω)) h1 4).trans h2
      have h4 : Even 4 := by decide
      simpa only [h4.pow_abs] using h3
    have iS : Integrable (fun ω => ∑ q ∈ grid, w * z q ω ^ 4) (lawLeft lam) :=
      integrable_finsetSum _ fun q hq => (hz4 q hq).1.const_mul w
    have iY : Integrable (fun ω => Y ω ^ 4) (lawLeft lam) := by
      refine Integrable.mono' iS (hYm.pow_const 4).aestronglyMeasurable
        (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (Even.pow_nonneg (by decide) _)]
      exact hY4pt ω
    have bY : ∫ ω, Y ω ^ 4 ∂lawLeft lam ≤ M := by
      refine (integral_mono iY iS hY4pt).trans ?_
      rw [integral_finsetSum _ fun q hq => (hz4 q hq).1.const_mul w]
      have h1 : ∑ q ∈ grid, ∫ ω, w * z q ω ^ 4 ∂lawLeft lam ≤ ∑ _q ∈ grid, w * M := by
        refine Finset.sum_le_sum fun q hq => ?_
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hz4 q hq).2 hw0
      rw [← Finset.sum_mul, hwsum, one_mul] at h1
      exact h1
    have h00 : ((0, 0) : ℕ × ℕ) ∈ grid := by simp [hgrid]
    obtain ⟨X, hX⟩ : ∃ X : LineEnv → ℝ, X = z (0, 0) := ⟨_, rfl⟩
    have hXeq : ∀ ω, X ω = (sel (respS 0 ω 0 N 0 0) - m) / Q := by
      intro ω; simp [hX, hz]
    have hXm : Measurable X := by rw [hX]; exact hzm _
    have iX : Integrable (fun ω => X ω ^ 4) (lawLeft lam) := by rw [hX]; exact (hz4 _ h00).1
    have bX : ∫ ω, X ω ^ 4 ∂lawLeft lam ≤ M := by rw [hX]; exact (hz4 _ h00).2
    -- the shifted copy has the same law
    have hcomp : ∀ g : LineEnv → ℝ, Measurable g →
        ∫ ω, g (T ω) ∂lawLeft lam = ∫ ω, g ω ∂lawLeft lam := by
      intro g hg'
      have h1 := integral_map (μ := lawLeft lam) hTmp.measurable.aemeasurable
        (f := g) hg'.aestronglyMeasurable
      rw [hTmp.map_eq] at h1
      exact h1.symm
    have iXs : Integrable (fun ω => X (T ω) ^ 4) (lawLeft lam) :=
      hTmp.integrable_comp_of_integrable (g := fun ω => X ω ^ 4) iX
    have bXs : ∫ ω, X (T ω) ^ 4 ∂lawLeft lam ≤ M := by
      rw [hcomp (fun ω => X ω ^ 4) (hXm.pow_const 4)]
      exact bX
    have hsw : ∀ ω ∉ E, X (T ω) - e ≤ Y ω ∧ Y ω ≤ X ω + e := by
      intro ω hω
      obtain ⟨h1, h2⟩ := hsand ω hω
      rw [hXeq, hXeq, hYeq]
      constructor
      · rw [div_sub' hQ0.ne']
        exact div_le_div_of_nonneg_right (by linarith [mul_comm e Q]) hQ0.le
      · rw [div_add' _ _ _ hQ0.ne']
        exact div_le_div_of_nonneg_right (by linarith) hQ0.le
    have hcore := P1_Average_core (lawLeft lam) X Y (fun ω => X (T ω)) hXm hYm
      (hXm.comp hTmp.measurable) M iX iY iXs bX bY bXs (hcomp X hXm) E p e s l hbad hp0 he0
      hs0 hl0 hsw
    have hfinal : ∫ ω, (Y ω - X ω) ^ 2 ∂lawLeft lam ≤ ε ^ 2 := by
      refine hcore.trans ?_
      have e1 : 3 * l * (e + s * p + (1 + 16 * M) / s)
          = 3 * l * (e + s * p) + 3 * l * ((1 + 16 * M) / s) := by ring
      rw [e1]
      linarith
    have e2 : (fun ω => (sel (avgS 0 ω N W) - sel (respS 0 ω 0 N 0 0)) ^ 2)
        = fun ω => Q ^ 2 * (Y ω - X ω) ^ 2 := by
      funext ω
      rw [hYeq, hXeq]
      field_simp
      ring
    rw [e2, integral_const_mul, mul_comm ε, mul_pow]
    exact mul_le_mul_of_nonneg_left hfinal (sq_nonneg _)
  -- the two responses
  refine ⟨?_, ?_⟩
  · refine hside Prod.fst measurable_fst (fmean lam N) ?_ (fun ω => rfl) ?_ rfl
    · intro ω a c
      have h1 : |(respS 0 ω 0 N a c).1 - ((a : ℝ) - c) / (N + 1) - fmean lam N|
          ≤ errS lam ω 0 N a c := le_max_left _ _
      have h2 : |((a : ℝ) - c) / ((N : ℝ) + 1)| = |(a : ℝ) - c| / ((N : ℝ) + 1) := by
        rw [abs_div, abs_of_pos (show (0:ℝ) < (N : ℝ) + 1 by positivity)]
      have h3 := abs_add_le (((a : ℝ) - c) / ((N : ℝ) + 1))
        ((respS 0 ω 0 N a c).1 - ((a : ℝ) - c) / (N + 1) - fmean lam N)
      have e3 : ((a : ℝ) - c) / ((N : ℝ) + 1)
          + ((respS 0 ω 0 N a c).1 - ((a : ℝ) - c) / (N + 1) - fmean lam N)
          = (respS 0 ω 0 N a c).1 - fmean lam N := by ring
      rw [e3, h2] at h3
      linarith
    · intro ω hω
      rw [hE] at hω
      exact (not_not.1 hω).1
  · refine hside Prod.snd measurable_snd (gmean lam N) ?_ (fun ω => rfl) ?_ rfl
    · intro ω a c
      have h1 : |(respS 0 ω 0 N a c).2 - ((c : ℝ) - a) / (N + 1) - gmean lam N|
          ≤ errS lam ω 0 N a c := le_max_right _ _
      have h2 : |((c : ℝ) - a) / ((N : ℝ) + 1)| = |(a : ℝ) - c| / ((N : ℝ) + 1) := by
        rw [abs_div, abs_of_pos (show (0:ℝ) < (N : ℝ) + 1 by positivity), abs_sub_comm]
      have h3 := abs_add_le (((c : ℝ) - a) / ((N : ℝ) + 1))
        ((respS 0 ω 0 N a c).2 - ((c : ℝ) - a) / (N + 1) - gmean lam N)
      have e3 : ((c : ℝ) - a) / ((N : ℝ) + 1)
          + ((respS 0 ω 0 N a c).2 - ((c : ℝ) - a) / (N + 1) - gmean lam N)
          = (respS 0 ω 0 N a c).2 - gmean lam N := by ring
      rw [e3, h2] at h3
      linarith
    · intro ω hω
      rw [hE] at hω
      exact (not_not.1 hω).2

end ArwHyper

#print axioms ArwHyper.P1_Average_holds
