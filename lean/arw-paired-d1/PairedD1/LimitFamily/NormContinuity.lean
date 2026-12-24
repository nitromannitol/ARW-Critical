/-
The exponential norm is continuous under convergence in law when all exponential moments are
bounded: every positive exponential moment converges, by truncation, and the norm is read off
from the moments, with the convexity of the exponential for the strict inequality above it.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Common.LimitSteps
import PairedD1.LimitFamily.Basics

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- A bound on the lower integral of an exponential gives integrability and the same bound. -/
private lemma L9a_int {α : Type} [MeasurableSpace α] (μ : Measure α) (X : α → ℝ)
    (hX : Measurable X) (t C : ℝ) (hC : 0 ≤ C)
    (h : ∫⁻ e, ENNReal.ofReal (Real.exp (t * X e)) ∂μ ≤ ENNReal.ofReal C) :
    Integrable (fun e => Real.exp (t * X e)) μ ∧ ∫ e, Real.exp (t * X e) ∂μ ≤ C := by
  have hm : AEStronglyMeasurable (fun e => Real.exp (t * X e)) μ :=
    (Real.measurable_exp.comp (hX.const_mul t)).aestronglyMeasurable
  have h0 : 0 ≤ᵐ[μ] fun e => Real.exp (t * X e) :=
    Eventually.of_forall fun e => (Real.exp_pos _).le
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal h0).2 (h.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 hm]
  exact ENNReal.toReal_le_of_le_ofReal hC h

/-- The error made by truncating the variable in an exponential. -/
private lemma L9a_trunc (t K x : ℝ) (ht : 0 ≤ t) :
    Real.exp (t * min x K) ≤ Real.exp (t * x) ∧
      Real.exp (t * x) - Real.exp (t * min x K)
        ≤ Real.exp (-(t * K)) * Real.exp (2 * t * x) := by
  refine ⟨Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (min_le_left _ _) ht), ?_⟩
  rcases le_total x K with h | h
  · rw [min_eq_left h, sub_self]
    positivity
  · rw [min_eq_right h, ← Real.exp_add]
    refine (sub_le_self _ (Real.exp_pos _).le).trans (Real.exp_le_exp.2 ?_)
    nlinarith [mul_le_mul_of_nonneg_left h ht]

/-- A smaller positive multiple of the exponent, by convexity. -/
private lemma L9a_convex {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (Y : α → ℝ) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hY : Integrable (fun e => Real.exp (Y e)) μ)
    (hθ : Integrable (fun e => Real.exp (θ * Y e)) μ) :
    ∫ e, Real.exp (θ * Y e) ∂μ ≤ 1 - θ + θ * ∫ e, Real.exp (Y e) ∂μ := by
  have hpt : ∀ e, Real.exp (θ * Y e) ≤ (1 - θ) + θ * Real.exp (Y e) := by
    intro e
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Y e))
      (sub_nonneg.2 h1) h0 (sub_add_cancel 1 θ)
    simpa [smul_eq_mul] using h
  have hi : Integrable (fun e => (1 - θ) + θ * Real.exp (Y e)) μ :=
    (integrable_const _).add (hY.const_mul θ)
  refine (integral_mono hθ hi hpt).trans_eq ?_
  rw [integral_add (integrable_const _) (hY.const_mul θ), integral_const_mul, integral_const,
    probReal_univ, one_smul]

theorem L9a_holds : L9a := by
  intro E Ω _ _ μ P _ _ X Z hX hZ hX0 hZ0 hlaw hmom
  -- truncated exponentials as test functions
  have htr : ∀ t K : ℝ, 0 ≤ t → 0 ≤ K →
      Tendsto (fun j => ∫ e, Real.exp (t * min (X j e) K) ∂μ) atTop
        (𝓝 (∫ ω, Real.exp (t * min (Z ω) K) ∂P)) := by
    intro t K ht hK
    have hc : Continuous fun x : ℝ => Real.exp (t * min (max x 0) K) := by fun_prop
    have hb : ∀ x : ℝ, ‖Real.exp (t * min (max x 0) K)‖ ≤ Real.exp (t * K) := by
      intro x
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (min_le_right _ _) ht)
    have h := hlaw (BoundedContinuousFunction.ofNormedAddCommGroup _ hc _ hb)
    simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] at h
    simpa only [max_eq_left (hX0 _ _), max_eq_left (hZ0 _)] using h
  have htrint : ∀ {α : Type} [MeasurableSpace α] (ρ : Measure α) [IsProbabilityMeasure ρ]
      (Y : α → ℝ), Measurable Y → (∀ e, 0 ≤ Y e) → ∀ t K : ℝ, 0 ≤ t → 0 ≤ K →
      Integrable (fun e => Real.exp (t * min (Y e) K)) ρ := by
    intro α _ ρ _ Y hY _ t K ht _
    refine Integrable.of_bound (C := Real.exp (t * K)) ?_ (Eventually.of_forall fun e => ?_)
    · exact (Real.measurable_exp.comp ((hY.min measurable_const).const_mul t)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (min_le_right _ _) ht)
  -- the moment bounds pass to the limit
  have hboth : ∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, 0 ≤ C ∧
      (∀ᶠ j in atTop, ∫⁻ e, ENNReal.ofReal (Real.exp (M * X j e)) ∂μ ≤ ENNReal.ofReal C) ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (M * Z ω)) ∂P ≤ ENNReal.ofReal C := by
    intro M hM
    obtain ⟨C, hC⟩ := hmom M
    have hC' : ∀ᶠ j in atTop, ∫⁻ e, ENNReal.ofReal (Real.exp (M * X j e)) ∂μ
        ≤ ENNReal.ofReal (C : ℝ) := by simpa only [ENNReal.ofReal_coe_nnreal] using hC
    refine ⟨C, C.2, hC', ?_⟩
    have hK : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal (Real.exp (M * min (Z ω) n)) ∂P
        ≤ ENNReal.ofReal (C : ℝ) := by
      intro n
      have hi := htrint P Z hZ hZ0 M n hM n.cast_nonneg
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
      refine ENNReal.ofReal_le_ofReal (le_of_tendsto (htr M n hM n.cast_nonneg) ?_)
      filter_upwards [hC'] with j hj
      obtain ⟨hint, hle⟩ := L9a_int μ (X j) (hX j) M C C.2 hj
      exact (integral_mono (htrint μ (X j) (hX j) (hX0 j) M n hM n.cast_nonneg) hint
        fun e => (L9a_trunc M n (X j e) hM).1).trans hle
    have hlim : ∀ ω, liminf (fun n : ℕ => ENNReal.ofReal (Real.exp (M * min (Z ω) n))) atTop
        = ENNReal.ofReal (Real.exp (M * Z ω)) := by
      intro ω
      refine Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (Z ω)] with n hn
      rw [min_eq_left hn]
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (M * Z ω)) ∂P
        = ∫⁻ ω, liminf (fun n : ℕ => ENNReal.ofReal (Real.exp (M * min (Z ω) n))) atTop ∂P := by
          simp only [hlim]
      _ ≤ liminf (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal (Real.exp (M * min (Z ω) n)) ∂P) atTop :=
          lintegral_liminf_le fun n => ENNReal.measurable_ofReal.comp
            (Real.measurable_exp.comp ((hZ.min measurable_const).const_mul M))
      _ ≤ ENNReal.ofReal (C : ℝ) :=
          liminf_le_of_frequently_le' (Frequently.of_forall hK)
  -- every exponential moment converges
  have hconv : ∀ t : ℝ, 0 < t →
      Tendsto (fun j => ∫ e, Real.exp (t * X j e) ∂μ) atTop
        (𝓝 (∫ ω, Real.exp (t * Z ω) ∂P)) := by
    intro t ht
    obtain ⟨C, hC0, hC, hCZ⟩ := hboth (2 * t) (by positivity)
    obtain ⟨D, hD0, hD, hDZ⟩ := hboth t ht.le
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hsmall : Tendsto (fun K : ℝ => Real.exp (-(t * K)) * C) atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop ht)).mul_const C
      rwa [zero_mul] at h
    obtain ⟨K, hKs, hK0⟩ := ((hsmall.eventually_lt_const (show (0 : ℝ) < ε / 3 by positivity)).and
      (eventually_ge_atTop 0)).exists
    have htail : ∀ {α : Type} [MeasurableSpace α] (ρ : Measure α) [IsProbabilityMeasure ρ]
        (Y : α → ℝ), Measurable Y → (∀ e, 0 ≤ Y e) →
        ∫⁻ e, ENNReal.ofReal (Real.exp (2 * t * Y e)) ∂ρ ≤ ENNReal.ofReal C →
        ∫⁻ e, ENNReal.ofReal (Real.exp (t * Y e)) ∂ρ ≤ ENNReal.ofReal D →
        |∫ e, Real.exp (t * Y e) ∂ρ - ∫ e, Real.exp (t * min (Y e) K) ∂ρ| < ε / 3 := by
      intro α _ ρ _ Y hY hY0 h2 h1
      obtain ⟨i2, b2⟩ := L9a_int ρ Y hY (2 * t) C hC0 h2
      obtain ⟨i1, -⟩ := L9a_int ρ Y hY t D hD0 h1
      have iK := htrint ρ Y hY hY0 t K ht.le hK0
      rw [← integral_sub i1 iK, abs_of_nonneg
        (integral_nonneg fun e => sub_nonneg.2 (L9a_trunc t K (Y e) ht.le).1)]
      refine lt_of_le_of_lt ?_ hKs
      refine (integral_mono (i1.sub iK) (i2.const_mul (Real.exp (-(t * K))))
        fun e => (L9a_trunc t K (Y e) ht.le).2).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left b2 (Real.exp_pos _).le
    filter_upwards [hC, hD, Metric.tendsto_nhds.1 (htr t K ht.le hK0) (ε / 3) (by positivity)]
      with j h2 h1 h3
    have a := htail μ (X j) (hX j) (hX0 j) h2 h1
    have b := htail P Z hZ hZ0 hCZ hDZ
    rw [Real.dist_eq] at h3 ⊢
    rw [abs_lt] at a b h3 ⊢
    constructor <;> linarith [a.1, a.2, b.1, b.2, h3.1, h3.2]
  -- the norm
  have hbdd : ∀ {α : Type} [MeasurableSpace α] (ρ : Measure α) (Y : α → ℝ),
      BddBelow {v : ℝ | 0 < v ∧ ∫⁻ e, ENNReal.ofReal (Real.exp (Y e / v)) ∂ρ ≤ 2} :=
    fun ρ Y => ⟨0, fun v hv => hv.1.le⟩
  have hmem : ∀ {α : Type} [MeasurableSpace α] (ρ : Measure α) (Y : α → ℝ) (v : ℝ),
      Integrable (fun e => Real.exp (v⁻¹ * Y e)) ρ →
      (∫⁻ e, ENNReal.ofReal (Real.exp (Y e / v)) ∂ρ ≤ 2 ↔ ∫ e, Real.exp (v⁻¹ * Y e) ∂ρ ≤ 2) := by
    intro α _ ρ Y v hi
    simp only [div_eq_inv_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun _ => (Real.exp_pos _).le), ENNReal.ofReal_le_ofNat]
  have hZint : ∀ t : ℝ, 0 ≤ t → Integrable (fun ω => Real.exp (t * Z ω)) P := by
    intro t ht
    obtain ⟨C, hC0, -, hCZ⟩ := hboth t ht
    exact (L9a_int P Z hZ t C hC0 hCZ).1
  have hXint : ∀ t : ℝ, 0 ≤ t → ∀ᶠ j in atTop, Integrable (fun e => Real.exp (t * X j e)) μ := by
    intro t ht
    obtain ⟨C, hC0, hC, -⟩ := hboth t ht
    filter_upwards [hC] with j hj
    exact (L9a_int μ (X j) (hX j) t C hC0 hj).1
  have hne : {v : ℝ | 0 < v ∧ ∫⁻ ω, ENNReal.ofReal (Real.exp (Z ω / v)) ∂P ≤ 2}.Nonempty := by
    obtain ⟨C, hC0, -, hCZ⟩ := hboth 1 zero_le_one
    obtain ⟨i1, b1⟩ := L9a_int P Z hZ 1 C hC0 hCZ
    simp only [one_mul] at i1 b1
    have hv : (0 : ℝ) < C + 1 := by positivity
    have hθ1 : (C + 1)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (by linarith)
    have hi := hZint (C + 1)⁻¹ (inv_nonneg.2 hv.le)
    refine ⟨C + 1, hv, (hmem P Z _ hi).2 ?_⟩
    have h := L9a_convex P Z (C + 1)⁻¹ (inv_nonneg.2 hv.le) hθ1 i1 hi
    have h2 : (C + 1)⁻¹ * C ≤ 1 := by
      rw [inv_mul_le_iff₀ hv]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left b1 (inv_nonneg.2 hv.le), inv_nonneg.2 hv.le]
  have hup : ∀ a : ℝ, normExp P Z < a → ∃ v < a, ∀ᶠ j in atTop,
      v ∈ {v : ℝ | 0 < v ∧ ∫⁻ e, ENNReal.ofReal (Real.exp (X j e / v)) ∂μ ≤ 2} := by
    intro a ha
    obtain ⟨w, ⟨hw0, hw⟩, hwa⟩ := exists_lt_of_csInf_lt hne ha
    set v := (w + a) / 2 with hv
    have hwv : w < v := by rw [hv]; linarith
    have hv0 : 0 < v := hw0.trans hwv
    refine ⟨v, by rw [hv]; linarith, ?_⟩
    have iw := hZint w⁻¹ (inv_nonneg.2 hw0.le)
    have iv := hZint v⁻¹ (inv_nonneg.2 hv0.le)
    have e : ∀ ω, w / v * (w⁻¹ * Z ω) = v⁻¹ * Z ω := fun ω => by field_simp
    have hθ1 : w / v < 1 := (div_lt_one hv0).2 hwv
    have h := L9a_convex P (fun ω => w⁻¹ * Z ω) (w / v) (div_pos hw0 hv0).le hθ1.le iw
      (by simpa only [e] using iv)
    simp only [e] at h
    have hlt : ∫ ω, Real.exp (v⁻¹ * Z ω) ∂P < 2 := by
      have := mul_le_mul_of_nonneg_left ((hmem P Z w iw).1 hw) (div_pos hw0 hv0).le
      linarith
    filter_upwards [(hconv v⁻¹ (inv_pos.2 hv0)).eventually_lt_const hlt,
      hXint v⁻¹ (inv_nonneg.2 hv0.le)] with j hj hi
    exact ⟨hv0, (hmem μ (X j) v hi).2 hj.le⟩
  rw [tendsto_order]
  constructor
  · intro a ha
    rcases lt_or_ge a 0 with h0 | h0
    · exact Eventually.of_forall fun j => h0.trans_le (Real.sInf_nonneg fun v hv => hv.1.le)
    obtain ⟨v, hav, hvZ⟩ := exists_between ha
    have hv0 : 0 < v := h0.trans_lt hav
    have iv := hZint v⁻¹ (inv_nonneg.2 hv0.le)
    have hgt : 2 < ∫ ω, Real.exp (v⁻¹ * Z ω) ∂P := by
      by_contra h
      exact (csInf_le (hbdd P Z) ⟨hv0, (hmem P Z v iv).2 (not_lt.1 h)⟩).not_gt hvZ
    obtain ⟨u, -, hu⟩ := hup _ (lt_add_one (normExp P Z))
    filter_upwards [(hconv v⁻¹ (inv_pos.2 hv0)).eventually_const_lt hgt,
      hXint v⁻¹ (inv_nonneg.2 hv0.le), hu] with j hj hi huj
    refine hav.trans_le (le_csInf ⟨u, huj⟩ fun w hw => ?_)
    by_contra hwv
    rw [not_le] at hwv
    have hle : ∀ e, Real.exp (v⁻¹ * X j e) ≤ Real.exp (w⁻¹ * X j e) := fun e =>
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (inv_anti₀ hw.1 hwv.le) (hX0 j e))
    have iw : Integrable (fun e => Real.exp (w⁻¹ * X j e)) μ := by
      refine ⟨(Real.measurable_exp.comp ((hX j).const_mul _)).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal
          (Eventually.of_forall fun _ => (Real.exp_pos _).le)).2 ?_⟩
      have h := hw.2
      simp only [div_eq_inv_mul] at h
      exact h.trans_lt ENNReal.ofNat_lt_top
    exact hj.not_ge ((integral_mono hi iw hle).trans ((hmem μ (X j) w iw).1 hw.2))
  · intro a ha
    obtain ⟨v, hva, hv⟩ := hup a ha
    filter_upwards [hv] with j hj
    exact (csInf_le (hbdd μ (X j)) hj).trans_lt hva

end ArwHyper
