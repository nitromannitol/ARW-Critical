/-
Activated random walk in dimension one: the two anchors around a point have close responses.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Common.LimitSteps
import PairedD1.LimitFamily.Basics

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- The mean of `|X|` is small when the mean of `X` is small, `X` is rarely above `β`, and `X` has
a second moment. -/
private lemma l4b_abs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : Measurable X) (h1 : Integrable X μ)
    (h2 : Integrable (fun ω => X ω ^ 2) μ) {β l : ℝ} (hβ : 0 ≤ β) (hl : 0 < l) :
    ∫ ω, |X ω| ∂μ ≤ 2 * β + l * μ.real {ω | β < X ω} + (∫ ω, X ω ^ 2 ∂μ) / l - ∫ ω, X ω ∂μ := by
  have hS : MeasurableSet {ω | β < X ω} := measurableSet_lt measurable_const hX
  set S := {ω | β < X ω} with hSdef
  have hi : Integrable (S.indicator fun _ => l) μ := (integrable_const l).indicator hS
  have hs : Integrable (fun ω => 2 * β + S.indicator (fun _ => l) ω) μ :=
    (integrable_const (2 * β)).add hi
  have hsq : Integrable (fun ω => 2 * β + S.indicator (fun _ => l) ω + X ω ^ 2 / l) μ :=
    hs.add (h2.div_const l)
  have hpt : ∀ ω, |X ω| ≤ 2 * β + S.indicator (fun _ => l) ω + X ω ^ 2 / l - X ω := by
    intro ω
    have h0 : 0 ≤ X ω ^ 2 / l := div_nonneg (sq_nonneg _) hl.le
    by_cases h : ω ∈ S
    · have hx : β < X ω := h
      have h3 : 2 * X ω ≤ l + X ω ^ 2 / l := by
        rw [← sub_nonneg]
        have e : l + X ω ^ 2 / l - 2 * X ω = (X ω - l) ^ 2 / l := by
          field_simp
          ring
        rw [e]
        exact div_nonneg (sq_nonneg _) hl.le
      rw [Set.indicator_of_mem h, abs_of_nonneg (hβ.trans hx.le)]
      linarith
    · have hx : X ω ≤ β := not_lt.1 h
      rw [Set.indicator_of_notMem h, abs_le]
      constructor <;> linarith
  refine (integral_mono h1.abs (hsq.sub h1) hpt).trans_eq ?_
  change ∫ ω, (2 * β + S.indicator (fun _ => l) ω + X ω ^ 2 / l - X ω) ∂μ = _
  rw [integral_sub hsq h1, integral_add hs (h2.div_const l), integral_add (integrable_const _) hi,
    integral_const, integral_div, integral_indicator_const l hS, probReal_univ, one_smul,
    smul_eq_mul, mul_comm (μ.real S)]

/-- The increment of one response between the two anchors is small with high probability. -/
private lemma l4b_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {W : Ω → ℝ} (hW : Measurable W) (hW2 : Integrable (fun ω => W ω ^ 2) μ)
    {T1 T2 : Ω → Ω} (hT1 : MeasurePreserving T1 μ μ) (hT2 : MeasurePreserving T2 μ μ)
    {k1 k2 Q M β δ ε : ℝ} (hQ : 0 < Q) (hε : 0 < ε) (hM : 0 ≤ M)
    (hV : ∫ ω, W ω ^ 2 ∂μ ≤ 2 * M * Q ^ 2) (hk : |k2 - k1| ≤ 2 * δ * Q)
    (hδ1 : δ ≤ 1) (hδ2 : δ ≤ ε ^ 2 / 32) (hβ0 : 0 ≤ β) (hβ : β ≤ ε ^ 2 / 32)
    (hp : μ {ω | β * Q < (W (T2 ω) + k2) - (W (T1 ω) + k1)}
      ≤ ENNReal.ofReal ((ε ^ 2 / 4) ^ 2 / (16 * (12 * M + 12)))) :
    μ {ω | ε * Q < |(W (T2 ω) + k2) - (W (T1 ω) + k1)|} ≤ ENNReal.ofReal (ε / 4) := by
  set X : Ω → ℝ := fun ω => (W (T2 ω) + k2) - (W (T1 ω) + k1) with hXdef
  have hXm : Measurable X :=
    ((hW.comp hT2.measurable).add_const k2).sub ((hW.comp hT1.measurable).add_const k1)
  have hWL : MemLp W 2 μ := (memLp_two_iff_integrable_sq hW.aestronglyMeasurable).2 hW2
  have h1L := hWL.comp_measurePreserving hT1
  have h2L := hWL.comp_measurePreserving hT2
  have hXL : MemLp X 2 μ := (h2L.add (memLp_const k2)).sub (h1L.add (memLp_const k1))
  have hX1 : Integrable X μ := hXL.integrable (by norm_num)
  have hX2 : Integrable (fun ω => X ω ^ 2) μ := hXL.integrable_sq
  have hcomp : ∀ (T : Ω → Ω), MeasurePreserving T μ μ → ∀ f : Ω → ℝ, Measurable f →
      ∫ ω, f (T ω) ∂μ = ∫ ω, f ω ∂μ := by
    intro T hT f hf
    rw [← integral_map hT.measurable.aemeasurable hf.aestronglyMeasurable, hT.map_eq]
  have i1 : Integrable (fun ω => W (T1 ω)) μ := h1L.integrable (by norm_num)
  have i2 : Integrable (fun ω => W (T2 ω)) μ := h2L.integrable (by norm_num)
  have s1 : Integrable (fun ω => W (T1 ω) ^ 2) μ := h1L.integrable_sq
  have s2 : Integrable (fun ω => W (T2 ω) ^ 2) μ := h2L.integrable_sq
  have hmean : ∫ ω, X ω ∂μ = k2 - k1 := by
    have a2 : Integrable (fun ω => W (T2 ω) + k2) μ := i2.add (integrable_const k2)
    have a1 : Integrable (fun ω => W (T1 ω) + k1) μ := i1.add (integrable_const k1)
    rw [hXdef, integral_sub a2 a1, integral_add i2 (integrable_const _),
      integral_add i1 (integrable_const _), hcomp T1 hT1 W hW, hcomp T2 hT2 W hW,
      integral_const, integral_const, probReal_univ, one_smul, one_smul]
    ring
  have hsecond : ∫ ω, X ω ^ 2 ∂μ ≤ (12 * M + 12) * Q ^ 2 := by
    have s12 : Integrable (fun ω => W (T2 ω) ^ 2 + W (T1 ω) ^ 2) μ := s2.add s1
    have s3 : Integrable (fun ω => 3 * (W (T2 ω) ^ 2 + W (T1 ω) ^ 2 + (k2 - k1) ^ 2)) μ :=
      (s12.add (integrable_const _)).const_mul 3
    have hm : ∫ ω, X ω ^ 2 ∂μ
        ≤ ∫ ω, 3 * (W (T2 ω) ^ 2 + W (T1 ω) ^ 2 + (k2 - k1) ^ 2) ∂μ := by
      refine integral_mono hX2 s3 fun ω => ?_
      simp only [hXdef]
      nlinarith [sq_nonneg (W (T2 ω) + W (T1 ω)), sq_nonneg (W (T2 ω) - (k2 - k1)),
        sq_nonneg (W (T1 ω) + (k2 - k1))]
    rw [integral_const_mul, integral_add s12 (integrable_const _), integral_add s2 s1,
      integral_const, probReal_univ, one_smul,
      hcomp T1 hT1 (fun ω => W ω ^ 2) (hW.pow_const 2),
      hcomp T2 hT2 (fun ω => W ω ^ 2) (hW.pow_const 2)] at hm
    have hk2 : (k2 - k1) ^ 2 ≤ 4 * Q ^ 2 := by
      have h3 : |k2 - k1| ≤ 2 * Q := by
        refine hk.trans ?_
        nlinarith
      have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      rw [sq_abs] at h4
      linarith
    nlinarith
  set K : ℝ := 12 * M + 12 with hK
  have hK0 : 0 < K := by positivity
  set τ : ℝ := ε ^ 2 / 4 with hτ
  have hτ0 : 0 < τ := by positivity
  set l : ℝ := Q * (4 * K / τ) with hl
  have hl0 : 0 < l := by positivity
  have hS : μ.real {ω | β * Q < X ω} ≤ τ ^ 2 / (16 * K) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hp
  have habs : ∫ ω, |X ω| ∂μ ≤ τ * Q := by
    refine (l4b_abs μ hXm hX1 hX2 (mul_nonneg hβ0 hQ.le) hl0).trans ?_
    have t1 : 2 * (β * Q) ≤ τ * Q / 4 := by
      have := mul_le_mul_of_nonneg_right hβ hQ.le
      rw [hτ]
      linarith
    have t2 : l * μ.real {ω | β * Q < X ω} ≤ τ * Q / 4 := by
      refine (mul_le_mul_of_nonneg_left hS hl0.le).trans_eq ?_
      rw [hl]
      field_simp
      ring
    have t3 : (∫ ω, X ω ^ 2 ∂μ) / l ≤ τ * Q / 4 := by
      rw [div_le_iff₀ hl0]
      refine hsecond.trans_eq ?_
      rw [hl]
      field_simp
    have t4 : -(∫ ω, X ω ∂μ) ≤ τ * Q / 4 := by
      rw [hmean]
      refine (neg_le_abs _).trans (hk.trans ?_)
      have := mul_le_mul_of_nonneg_right hδ2 hQ.le
      rw [hτ]
      linarith
    linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Eventually.of_forall fun ω => abs_nonneg (X ω)) hX1.abs (ε * Q)
  have hreal : μ.real {ω | ε * Q ≤ |X ω|} ≤ ε / 4 := by
    have h := hmarkov.trans habs
    have e : τ * Q = ε * Q * (ε / 4) := by
      rw [hτ]
      ring
    rw [e] at h
    exact le_of_mul_le_mul_left h (mul_pos hε hQ)
  calc μ {ω | ε * Q < |X ω|} ≤ μ {ω | ε * Q ≤ |X ω|} :=
        measure_mono fun ω (h : ε * Q < |X ω|) => h.le
    _ = ENNReal.ofReal (μ.real {ω | ε * Q ≤ |X ω|}) :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (ε / 4) := ENNReal.ofReal_le_ofReal hreal

/-- A variable whose exponential moment in units `Q` is bounded has a second moment. -/
private lemma l4b_second {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {W E : Ω → ℝ}
    (hW : Measurable W) (hE : Measurable E) (hWE : ∀ ω, |W ω| ≤ E ω) {Q M : ℝ} (hQ : 0 < Q)
    (hM : 0 ≤ M)
    (h : ∫⁻ ω, ENNReal.ofReal (Real.exp (1 * E ω / Q)) ∂μ ≤ ENNReal.ofReal M) :
    Integrable (fun ω => W ω ^ 2) μ ∧ ∫ ω, W ω ^ 2 ∂μ ≤ 2 * M * Q ^ 2 := by
  set f : Ω → ℝ := fun ω => Real.exp (1 * E ω / Q) with hf
  have hfm : Measurable f := ((hE.const_mul 1).div_const Q).exp
  have hf0 : 0 ≤ᵐ[μ] f := Eventually.of_forall fun ω => (Real.exp_pos _).le
  have hfi : Integrable f μ :=
    ⟨hfm.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hf0).2 (h.trans_lt ENNReal.ofReal_lt_top)⟩
  have hfle : ∫ ω, f ω ∂μ ≤ M := by
    rw [integral_eq_lintegral_of_nonneg_ae hf0 hfm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hM h
  have hpt : ∀ ω, W ω ^ 2 ≤ 2 * Q ^ 2 * f ω := by
    intro ω
    have h0 : 0 ≤ E ω / Q := div_nonneg ((abs_nonneg _).trans (hWE ω)) hQ.le
    have h1 := Real.quadratic_le_exp_of_nonneg h0
    have h2 : W ω ^ 2 ≤ E ω ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hWE ω) 2
      rwa [sq_abs] at this
    have h3 : E ω ^ 2 = 2 * Q ^ 2 * ((E ω / Q) ^ 2 / 2) := by
      field_simp
    refine h2.trans (h3.le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    simp only [hf, one_mul]
    linarith
  have hWi : Integrable (fun ω => W ω ^ 2) μ := by
    refine (hfi.const_mul (2 * Q ^ 2)).mono' (hW.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt ω
  refine ⟨hWi, (integral_mono hWi (hfi.const_mul _) hpt).trans ?_⟩
  rw [integral_const_mul]
  have := mul_le_mul_of_nonneg_left hfle (by positivity : (0 : ℝ) ≤ 2 * Q ^ 2)
  linarith

/-- A small `γ` makes the second term of the increase bound small. -/
private lemma l4b_gamma {b t C η : ℝ} (hb : 0 < b) (hη : 0 < η) :
    ∃ g : ℝ, 0 < g ∧ g < 1 / 4 ∧ C * (g ^ b * (t + Real.log (2 / g))) ≤ η := by
  have h0 : Tendsto (fun g : ℝ => g ^ b) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 b (Or.inr hb.le)).tendsto
    rw [Real.zero_rpow hb.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h1 := tendsto_log_mul_rpow_nhdsGT_zero hb
  have h2 : Tendsto (fun g : ℝ => C * ((t + Real.log 2) * g ^ b - Real.log g * g ^ b))
      (𝓝[>] 0) (𝓝 (C * ((t + Real.log 2) * 0 - 0))) :=
    ((h0.const_mul _).sub h1).const_mul C
  rw [mul_zero, sub_zero, mul_zero] at h2
  have h3 : ∀ᶠ g in 𝓝[>] (0 : ℝ),
      C * ((t + Real.log 2) * g ^ b - Real.log g * g ^ b) < η := h2.eventually_lt_const hη
  have h4 : ∀ᶠ g in 𝓝[>] (0 : ℝ), g < 1 / 4 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  have h5 : ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g := self_mem_nhdsWithin
  obtain ⟨g, ⟨hg3, hg4⟩, hg5⟩ := ((h3.and h4).and h5).exists
  refine ⟨g, hg5, hg4, le_of_eq_of_le ?_ hg3.le⟩
  rw [Real.log_div two_ne_zero hg5.ne']
  ring

theorem L4b_holds (𝓜 : Set Model) : L4b 𝓜 := by
  intro _ hMom _ hShift hInc hAnchor lam b B hc α γ ε δ₁ hε hδ₁
  have hlam := hc.1
  have hb := hc.2.1
  obtain ⟨M0, Qu, mu, hMom⟩ := hMom lam b B 1 hlam hb hc.2.2.1 hc.2.2.2 zero_le_one
  set M : ℝ := max M0 0 with hMdef
  have hM : 0 ≤ M := le_max_right _ _
  set p0 : ℝ := (ε ^ 2 / 4) ^ 2 / (16 * (12 * M + 12)) with hp0def
  have hp0 : 0 < p0 := by positivity
  obtain ⟨CI, hCI, hInc⟩ := hInc lam b B hc
  have hL : (1 : ℝ) ≤ |α| + |γ| + 4 := by
    have h1 := abs_nonneg α
    have h2 := abs_nonneg γ
    linarith
  obtain ⟨CL, hCL, hInc⟩ := hInc _ hL
  set t : ℝ := max 1 (Real.log (2 * CI / p0)) with htdef
  have ht1 : 1 ≤ t := le_max_left _ _
  have htp : CI * Real.exp (-t) ≤ p0 / 2 := by
    have h1 : 0 < 2 * CI / p0 := by positivity
    have h2 : Real.exp (-t) ≤ (2 * CI / p0)⁻¹ := by
      rw [← Real.exp_log h1, ← Real.exp_neg]
      exact Real.exp_le_exp.2 (neg_le_neg (le_max_right _ _))
    refine (mul_le_mul_of_nonneg_left h2 hCI.le).trans_eq ?_
    field_simp
  set η : ℝ := min (ε / 4) (p0 / 4) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : η ≤ ε / 4 := min_le_left _ _
  have hη2 : η ≤ p0 / 4 := min_le_right _ _
  have hε32 : (0 : ℝ) < ε ^ 2 / 32 := by positivity
  obtain ⟨g, hg0, hg4, hgs⟩ := l4b_gamma (b := b) (t := t) (C := CL) (η := ε ^ 2 / 64) hb
    (by positivity)
  set δ : ℝ := min (min δ₁ 1) (min (ε ^ 2 / 32) (ε ^ 2 / 64 * g / (6 * CL))) with hδdef
  have hδ : 0 < δ := lt_min (lt_min hδ₁ one_pos) (lt_min hε32 (by positivity))
  have hδ1' : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ2 : δ ≤ ε ^ 2 / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ ε ^ 2 / 64 * g / (6 * CL) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨QI, mI, hInc⟩ := hInc g hg0 hg4
  obtain ⟨QA, mA, hAnchor⟩ := hAnchor lam b B hc (|α| + |γ| + 2) δ η hδ hη
  refine ⟨δ, max Qu (max QI QA), max mu (max mI mA), hδ, hδ1', ?_⟩
  intro n Q hQ hQ1 m hm0 hm1 hmn θ
  have hQm : 0 < Q m := hQ.pos m hm1 hmn
  have hD : 0 < bigD Q m := by
    unfold bigD
    positivity
  have hQu : Qu ≤ Q 1 := (le_max_left _ _).trans hQ1
  have hQI : QI ≤ Q 1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hQ1
  have hQA : QA ≤ Q 1 := ((le_max_right _ _).trans (le_max_right _ _)).trans hQ1
  have hmu : mu ≤ m := (le_max_left _ _).trans hm0
  have hmI : mI ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm0
  have hmA : mA ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm0
  have hα := abs_nonneg α
  have hγ := abs_nonneg γ
  have hbd : ∀ x y : ℝ, |x| ≤ |α| + |γ| → |y| ≤ 2 * δ → |x + y| ≤ |α| + |γ| + 2 := by
    intro x y hx hy
    refine (abs_add_le _ _).trans ?_
    linarith
  have h2δ : |2 * δ| ≤ 2 * δ := (abs_of_nonneg (by positivity)).le
  have hn2δ : |-(2 * δ)| ≤ 2 * δ := by rwa [abs_neg]
  have hαb : |α| ≤ |α| + |γ| := by linarith
  have hγb : |γ| ≤ |α| + |γ| := by linarith
  obtain ⟨T1, Δ1, A1, j1, hT1, -, hid1, hA1, hj1, hΔ1⟩ := hAnchor n Q hQ hQA m hmA hm1 hmn θ
    (α - 2 * δ) (γ - 2 * δ) (by rw [sub_eq_add_neg]; exact hbd _ _ hαb hn2δ)
    (by rw [sub_eq_add_neg]; exact hbd _ _ hγb hn2δ)
  obtain ⟨T2, Δ2, A2, j2, hT2, -, hid2, hA2, hj2, hΔ2⟩ := hAnchor n Q hQ hQA m hmA hm1 hmn θ
    (α + 2 * δ) (γ + 2 * δ) (hbd _ _ hαb h2δ) (hbd _ _ hγb h2δ)
  rw [show γ - 2 * δ - (α - 2 * δ) = γ - α by ring] at hj1
  rw [show γ + 2 * δ - (α + 2 * δ) = γ - α by ring] at hj2
  have hj : |(j2 : ℝ) - j1| ≤ 2 * δ * Q m := by
    have h1 := abs_sub_le (j2 : ℝ) ((γ - α) * Q m) j1
    rw [abs_sub_comm ((γ - α) * Q m)] at h1
    linarith
  -- the two responses at zero input
  have hmeas := (hShift lam hlam).1 θ 0 m 0 0
  set U : LineEnv → ℝ := fun ω => (resp lam θ ω 0 m 0 0).1 with hUdef
  set V : LineEnv → ℝ := fun ω => (resp lam θ ω 0 m 0 0).2 with hVdef
  have hUm : Measurable U := measurable_fst.comp hmeas
  have hVm : Measurable V := measurable_snd.comp hmeas
  have hEm : Measurable fun ω => errZero lam θ ω m := hUm.abs.max hVm.abs
  have hmom : ∫⁻ ω, ENNReal.ofReal (Real.exp (1 * errZero lam θ ω m / Q m)) ∂lawLeft lam
      ≤ ENNReal.ofReal M :=
    (hMom n Q hQ hQu m hmu hm1 hmn θ).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  obtain ⟨hU2, hUV⟩ := l4b_second (lawLeft lam) hUm hEm (fun ω => le_max_left _ _) hQm hM hmom
  obtain ⟨hV2, hVV⟩ := l4b_second (lawLeft lam) hVm hEm (fun ω => le_max_right _ _) hQm hM hmom
  -- the exceptional sets
  set N : Set LineEnv := {ω | ¬ (resp lam θ ω 0 m A1 (Δ1 ω)
      = resp lam θ (T1 ω) 0 m 0 0 + (-(j1 : ℝ), (j1 : ℝ))
    ∧ resp lam θ ω 0 m A2 (Δ2 ω)
      = resp lam θ (T2 ω) 0 m 0 0 + (-(j2 : ℝ), (j2 : ℝ)))} with hNdef
  have hN : lawLeft lam N = 0 := ae_iff.1 (hid1.and hid2)
  set B1 : Set LineEnv := {ω | δ * bigD Q m < |(Δ1 ω : ℝ) - (γ - 2 * δ) * bigD Q m|} with hB1
  set B2 : Set LineEnv := {ω | δ * bigD Q m < |(Δ2 ω : ℝ) - (γ + 2 * δ) * bigD Q m|} with hB2
  set β : ℝ := CL * (6 * δ / g + g ^ b * (t + Real.log (2 / g))) with hβdef
  have hlog : 0 ≤ Real.log (2 / g) := Real.log_nonneg (by
    rw [le_div_iff₀ hg0]
    linarith)
  have hβ0 : 0 ≤ β := by
    have : 0 ≤ t := zero_le_one.trans ht1
    have : 0 ≤ g ^ b := Real.rpow_nonneg hg0.le _
    positivity
  have hβ : β ≤ ε ^ 2 / 32 := by
    have h1 : CL * (6 * δ / g) ≤ ε ^ 2 / 64 := by
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 6 * CL)).1 hδ3
      rw [← mul_div_assoc, div_le_iff₀ hg0]
      linarith
    rw [hβdef, mul_add]
    linarith
  -- the increase bound
  set I : Set LineEnv := {ω | ∃ a c a' c' : ℤ,
      |(a : ℝ)| ≤ (|α| + |γ| + 4) * bigD Q m ∧ |(c : ℝ)| ≤ (|α| + |γ| + 4) * bigD Q m ∧
      |(a' : ℝ)| ≤ (|α| + |γ| + 4) * bigD Q m ∧ |(c' : ℝ)| ≤ (|α| + |γ| + 4) * bigD Q m ∧
      a ≤ a' ∧ c ≤ c' ∧
      CL * (max ((a' : ℝ) - a) ((c' : ℝ) - c) / (g * bigD Q m)
          + g ^ b * (t + Real.log (2 / g))) * Q m
        < max ((resp lam θ ω 0 m a' c').1 - (resp lam θ ω 0 m a c).1)
            ((resp lam θ ω 0 m a' c').2 - (resp lam θ ω 0 m a c).2)} with hIdef
  have hI : lawLeft lam I ≤ ENNReal.ofReal (CI * Real.exp (-t)) :=
    hInc n Q hQ hQI m hmI hm1 hmn θ t ht1
  have hbad : lawLeft lam (I ∪ B1 ∪ B2 ∪ N) ≤ ENNReal.ofReal p0 := by
    have h1 : lawLeft lam (I ∪ B1 ∪ B2 ∪ N)
        ≤ lawLeft lam I + lawLeft lam B1 + lawLeft lam B2 + lawLeft lam N :=
      (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
        (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)
    rw [hN, add_zero] at h1
    refine h1.trans ((add_le_add (add_le_add hI hΔ1) hΔ2).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) hη.le, ← ENNReal.ofReal_add (by positivity) hη.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hsub : ∀ ω, ω ∉ B1 → ω ∉ B2 → ω ∉ N →
      β * Q m < max ((V (T2 ω) + j2) - (V (T1 ω) + j1)) ((U (T2 ω) + -j2) - (U (T1 ω) + -j1)) →
      ω ∈ I := by
    intro ω h1 h2 hn hlt
    rw [hNdef, Set.mem_ofPred_eq, not_not] at hn
    rw [hB1, Set.mem_ofPred_eq, not_lt] at h1
    rw [hB2, Set.mem_ofPred_eq, not_lt] at h2
    have c1 := abs_le.1 h1
    have c2 := abs_le.1 h2
    have a1 := abs_le.1 hA1
    have a2 := abs_le.1 hA2
    have hδD : δ * bigD Q m ≤ 1 * bigD Q m := mul_le_mul_of_nonneg_right hδ1 hD.le
    have hδD0 : 0 < δ * bigD Q m := mul_pos hδ hD
    have hαD1 : α * bigD Q m ≤ |α| * bigD Q m := mul_le_mul_of_nonneg_right (le_abs_self _) hD.le
    have hαD2 : -|α| * bigD Q m ≤ α * bigD Q m :=
      mul_le_mul_of_nonneg_right (neg_abs_le _) hD.le
    have hγD1 : γ * bigD Q m ≤ |γ| * bigD Q m := mul_le_mul_of_nonneg_right (le_abs_self _) hD.le
    have hγD2 : -|γ| * bigD Q m ≤ γ * bigD Q m :=
      mul_le_mul_of_nonneg_right (neg_abs_le _) hD.le
    have hαD0 : 0 ≤ |α| * bigD Q m := mul_nonneg hα hD.le
    have hγD0 : 0 ≤ |γ| * bigD Q m := mul_nonneg hγ hD.le
    have haa : (A1 : ℝ) ≤ A2 := by linarith [a1.2, a2.1]
    have hcc : (Δ1 ω : ℝ) ≤ Δ2 ω := by linarith [c1.2, c2.1]
    rw [hIdef, Set.mem_ofPred_eq]
    refine ⟨A1, Δ1 ω, A2, Δ2 ω, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩,
      abs_le.2 ⟨?_, ?_⟩, by exact_mod_cast haa, by exact_mod_cast hcc, ?_⟩
    · linarith [a1.1]
    · linarith [a1.2]
    · linarith [c1.1]
    · linarith [c1.2]
    · linarith [a2.1]
    · linarith [a2.2]
    · linarith [c2.1]
    · linarith [c2.2]
    have hmax : max ((A2 : ℝ) - A1) ((Δ2 ω : ℝ) - Δ1 ω) ≤ 6 * δ * bigD Q m :=
      max_le (by linarith [a1.1, a2.2]) (by linarith [c1.1, c2.2])
    have hfrac : max ((A2 : ℝ) - A1) ((Δ2 ω : ℝ) - Δ1 ω) / (g * bigD Q m) ≤ 6 * δ / g := by
      rw [div_le_div_iff₀ (mul_pos hg0 hD) hg0]
      have := mul_le_mul_of_nonneg_right hmax hg0.le
      linarith
    have hle : CL * (max ((A2 : ℝ) - A1) ((Δ2 ω : ℝ) - Δ1 ω) / (g * bigD Q m)
        + g ^ b * (t + Real.log (2 / g))) * Q m ≤ β * Q m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCL.le) hQm.le
    refine hle.trans_lt (hlt.trans_eq ?_)
    rw [hn.1, hn.2, max_comm]
    rfl
  -- the two increments are small
  have hXU : lawLeft lam {ω | ε * Q m < |(U (T2 ω) + -j2) - (U (T1 ω) + -j1)|}
      ≤ ENNReal.ofReal (ε / 4) := by
    refine l4b_one (lawLeft lam) hUm hU2 hT1 hT2 hQm hε hM hUV ?_ hδ1 hδ2 hβ0 hβ ?_
    · rwa [neg_sub_neg, abs_sub_comm]
    refine (measure_mono fun ω hω => ?_).trans hbad
    by_cases h1 : ω ∈ B1
    · exact Or.inl (Or.inl (Or.inr h1))
    by_cases h2 : ω ∈ B2
    · exact Or.inl (Or.inr h2)
    by_cases hn : ω ∈ N
    · exact Or.inr hn
    exact Or.inl (Or.inl (Or.inl (hsub ω h1 h2 hn (lt_of_lt_of_le hω (le_max_right _ _)))))
  have hXV : lawLeft lam {ω | ε * Q m < |(V (T2 ω) + j2) - (V (T1 ω) + j1)|}
      ≤ ENNReal.ofReal (ε / 4) := by
    refine l4b_one (lawLeft lam) hVm hV2 hT1 hT2 hQm hε hM hVV hj hδ1 hδ2 hβ0 hβ ?_
    refine (measure_mono fun ω hω => ?_).trans hbad
    by_cases h1 : ω ∈ B1
    · exact Or.inl (Or.inl (Or.inr h1))
    by_cases h2 : ω ∈ B2
    · exact Or.inl (Or.inr h2)
    by_cases hn : ω ∈ N
    · exact Or.inr hn
    exact Or.inl (Or.inl (Or.inl (hsub ω h1 h2 hn (lt_of_lt_of_le hω (le_max_left _ _)))))
  set EU : Set LineEnv := {ω | ε * Q m < |(U (T2 ω) + -j2) - (U (T1 ω) + -j1)|} with hEU
  set EV : Set LineEnv := {ω | ε * Q m < |(V (T2 ω) + j2) - (V (T1 ω) + j1)|} with hEV
  refine (measure_mono (t := B1 ∪ B2 ∪ N ∪ EU ∪ EV) fun ω hω => ?_).trans ?_
  · by_contra hcon
    simp only [Set.mem_union, not_or] at hcon
    obtain ⟨⟨⟨⟨h1, h2⟩, hn⟩, hu⟩, hv⟩ := hcon
    rw [hNdef, Set.mem_ofPred_eq, not_not] at hn
    rw [hB1, Set.mem_ofPred_eq, not_lt] at h1
    rw [hB2, Set.mem_ofPred_eq, not_lt] at h2
    rw [hEU, Set.mem_ofPred_eq, not_lt] at hu
    rw [hEV, Set.mem_ofPred_eq, not_lt] at hv
    refine hω ⟨A1, Δ1 ω, A2, Δ2 ω, hA1, h1, hA2, h2, ?_⟩
    rw [hn.1, hn.2]
    refine max_le ?_ ?_
    · refine le_of_eq_of_le ?_ hu
      rw [abs_sub_comm]
      rfl
    · refine le_of_eq_of_le ?_ hv
      rw [abs_sub_comm]
      rfl
  · have h1 : lawLeft lam (B1 ∪ B2 ∪ N ∪ EU ∪ EV)
        ≤ lawLeft lam B1 + lawLeft lam B2 + lawLeft lam N + lawLeft lam EU + lawLeft lam EV :=
      (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
        (add_le_add ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)) le_rfl)
    rw [hN, add_zero] at h1
    refine h1.trans ((add_le_add (add_le_add (add_le_add hΔ1 hΔ2) hXU) hXV).trans ?_)
    have h4 : (0 : ℝ) ≤ ε / 4 := by positivity
    rw [← ENNReal.ofReal_add hη.le hη.le, ← ENNReal.ofReal_add (by positivity) h4,
      ← ENNReal.ofReal_add (by positivity) h4]
    exact ENNReal.ofReal_le_ofReal (by linarith)

end ArwHyper
