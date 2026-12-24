/-
Line 952: the norm of the limit at length one is `κ`.

Measurability of the family at one level is in `LimitFamily/DiscreteMeasurable.lean`, whose only premise is `LineShiftStmt`.
The copies of the discrete maps at zero input converge in probability to the limit (`PointsStmt`),
they have all exponential moments uniformly (`UniformMoment`), so their norms converge; and the
norm of the discrete residual, divided by the unit, tends to `κ` (`ScaleHyp.norm`).
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Common.LimitSteps
import PairedD1.LimitFamily.Basics
import PairedD1.LimitFamily.DiscreteMeasurable

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal BoundedContinuousFunction Pointwise

namespace ArwHyper

private lemma L11b_nonneg (p : ℝ × ℝ) : 0 ≤ bigger p := le_max_of_le_left (abs_nonneg _)

private lemma L11b_measurable : Measurable bigger := by
  unfold bigger
  fun_prop

private lemma L11b_lip (p p' : ℝ × ℝ) : |bigger p - bigger p'| ≤ bigger (p - p') :=
  (abs_max_sub_max_le_max _ _ _ _).trans
    (max_le_max (abs_abs_sub_abs_le_abs_sub _ _) (abs_abs_sub_abs_le_abs_sub _ _))

private lemma L11b_normExp_div {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ)
    {c : ℝ} (hc : 0 < c) : normExp μ (fun ω => X ω / c) = normExp μ X / c := by
  have h : {v : ℝ | 0 < v ∧ ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω / c / v)) ∂μ ≤ 2}
      = c⁻¹ • {v : ℝ | 0 < v ∧ ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω / v)) ∂μ ≤ 2} := by
    ext v
    rw [Set.mem_inv_smul_set_iff₀ hc.ne']
    simp only [Set.mem_ofPred_eq, smul_eq_mul, mul_pos_iff_of_pos_left hc, div_div]
  rw [normExp, normExp, h, Real.sInf_smul_of_nonneg (inv_nonneg.2 hc.le), smul_eq_mul,
    inv_mul_eq_div]

theorem L11b_holds (𝓜 : Set Model) : L11b 𝓜 := by
  intro hU hshift hpts hnl lam b B κ q S hS φ hφ r
  have hresp := (hshift lam hS.lam_mem).1
  set W : ℕ → LineEnv → ℝ × ℝ :=
    fun j ω => discAt lam (S.θ (φ j)) S (φ j) 0 1 0 0 ω with hW
  set Z : r.Ω → ℝ := fun ω => bigger (limF r 0 1 0 0 ω, limG r 0 1 0 0 ω) with hZ
  have mW : ∀ j, Measurable (W j) := by
    intro j
    have h := hresp (S.θ (φ j)) ⌊(S.n (φ j) : ℚ) * 0⌋
      (⌊(S.n (φ j) : ℚ) * 1⌋ - ⌊(S.n (φ j) : ℚ) * 0⌋).toNat 0 0
    exact (h.fst.div_const _).prodMk (h.snd.div_const _)
  have mlim : Measurable fun ω => (limF r 0 1 0 0 ω, limG r 0 1 0 0 ω) :=
    (Measurable.comp (g := fun z : (ℝ × ℝ) × r.Ω => limF r 0 1 z.1.1 z.1.2 z.2)
        (f := fun ω => (((0 : ℝ), (0 : ℝ)), ω)) (measurable_limF r 0 1)
        measurable_prodMk_left).prodMk
      (Measurable.comp (g := fun z : (ℝ × ℝ) × r.Ω => limG r 0 1 z.1.1 z.1.2 z.2)
        (f := fun ω => (((0 : ℝ), (0 : ℝ)), ω)) (measurable_limG r 0 1) measurable_prodMk_left)
  have myd : ∀ j, Measurable fun ω => ydisc r j 0 1 0 0 ω := fun j =>
    ((measurable_pi_apply _).comp (r.meas_d j)).prodMk
      ((measurable_pi_apply _).comp (r.meas_d j))
  -- the copies have the law of the discrete maps
  have hlaw : ∀ j, r.P.map (fun ω => ydisc r j 0 1 0 0 ω) = (lawLeft lam).map (W j) := by
    intro j
    set a' : ℚ := ratIn (S.inUnit (φ j)) 0 with ha'
    have hfl : ⌊S.inUnit (φ j) * (a' : ℝ)⌋ = 0 := by
      have hex : ∃ a : ℚ, ⌊S.inUnit (φ j) * (a : ℝ)⌋ = 0 := ⟨0, by simp⟩
      rw [ha', ratIn, dite_eq_left hex]
      exact hex.choose_spec
    set pr : (Coord → ℝ) → ℝ × ℝ :=
      fun y => (y (vc 0 1 a' a' false), y (vc 0 1 a' a' true)) with hpr
    have mpr : Measurable pr := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have mc : Measurable fun ω => coord lam S (φ j) ω := L5a_holds 𝓜 hshift lam S hS.lam_mem (φ j)
    have h1 : (fun ω => ydisc r j 0 1 0 0 ω) = pr ∘ r.Yd j := rfl
    have h2 : pr ∘ (fun ω => coord lam S (φ j) ω) = W j := by
      funext ω
      simp [hpr, hW, coord, vc, pick, hfl]
    rw [h1, ← Measure.map_map mpr (r.meas_d j), r.law j, Measure.map_map mpr mc, h2]
  -- they converge in probability
  have hprob : TendstoInMeasure r.P (fun j ω => bigger (ydisc r j 0 1 0 0 ω)) atTop Z := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have h := (hpts lam b B κ q S hS φ hφ r 0 1 zero_lt_one 0 0).2 (fun _ => 0) (fun _ => 0)
      (by simp) (by simp) (ε / 2) (half_pos hε)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
      fun j => measure_mono fun ω hω => ?_
    have h1 : ε ≤ |bigger (ydisc r j 0 1 0 0 ω) - Z ω| := by
      simpa [Real.norm_eq_abs] using hω
    have h2 := h1.trans (L11b_lip _ _)
    exact lt_of_lt_of_le (half_lt_self hε) h2
  -- hence in law
  have hconv : ∀ f : ℝ →ᵇ ℝ,
      Tendsto (fun j => ∫ ω, f (bigger (W j ω)) ∂lawLeft lam) atTop (𝓝 (∫ ω, f (Z ω) ∂r.P)) := by
    intro f
    have e : ∀ j, ∫ ω, f (bigger (W j ω)) ∂lawLeft lam
        = ∫ ω, f (bigger (ydisc r j 0 1 0 0 ω)) ∂r.P := by
      intro j
      have hf : Measurable fun p : ℝ × ℝ => f (bigger p) :=
        f.continuous.measurable.comp L11b_measurable
      rw [← integral_map (mW j).aemeasurable hf.aestronglyMeasurable, ← hlaw j,
        integral_map (myd j).aemeasurable hf.aestronglyMeasurable]
    simp only [e]
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨ms, -, hae⟩ := TendstoInMeasure.exists_seq_tendsto_ae
      (show TendstoInMeasure r.P (fun n ω => bigger (ydisc r (ns n) 0 1 0 0 ω)) atTop Z from
        fun ε hε => (hprob ε hε).comp hns)
    refine ⟨ms, tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => ?_) (integrable_const _) (fun n => ?_) ?_⟩
    · exact (f.continuous.measurable.comp
        (L11b_measurable.comp (myd _))).aestronglyMeasurable
    · exact ae_of_all _ fun ω => f.norm_coe_le_norm _
    · filter_upwards [hae] with ω h
      exact (f.continuous.tendsto _).comp h
  -- what holds at all large levels
  have hn : Tendsto (fun j => S.n (φ j)) atTop atTop := hS.n_top.comp hφ.tendsto_atTop
  have heq : ∀ j, 1 ≤ S.n (φ j) → 0 < S.unit (φ j) ∧ ∀ ω,
      bigger (W j ω) = errZero lam (S.θ (φ j)) ω (S.n (φ j)) / S.unit (φ j) := by
    intro j hj
    have hu : 0 < S.unit (φ j) := hS.pos _ _ hj
    refine ⟨hu, fun ω => ?_⟩
    have e0 : ⌊(S.n (φ j) : ℚ) * 0⌋ = 0 := by simp
    have e1 : (⌊(S.n (φ j) : ℚ) * 1⌋ - 0).toNat = S.n (φ j) := by simp
    simp only [hW, discAt, e0, e1, bigger, errZero, abs_div, abs_of_pos hu]
    exact (max_div_div_right hu.le _ _)
  have hmom : ∀ M : ℝ, ∃ C : ℝ≥0, ∀ᶠ j in atTop,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (M * bigger (W j ω))) ∂lawLeft lam ≤ C := by
    intro M
    obtain ⟨C, Q0, m0, hC⟩ := hU lam b B (max M 0) hS.lam_mem hS.b_pos hS.b_le hS.B_lt
      (le_max_right _ _)
    refine ⟨C.toNNReal, ?_⟩
    filter_upwards [hn.eventually_ge_atTop m0, hn.eventually_ge_atTop 1,
      (hS.low_top.comp hφ.tendsto_atTop).eventually_ge_atTop Q0] with j h0 h1 h2
    have hsc : ScalesUpTo lam b B (S.Q (φ j)) (S.n (φ j)) :=
      ⟨fun m hm _ => hS.pos _ m hm, fun k m hk hkm _ => hS.ratio _ k m hk hkm,
        fun m hm _ θ => hS.moment _ m hm θ⟩
    refine le_trans (lintegral_mono fun ω => ?_)
      (hC _ _ hsc h2 _ h0 h1 le_rfl (S.θ (φ j)))
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    refine (mul_le_mul_of_nonneg_right (le_max_left M 0) (L11b_nonneg _)).trans_eq ?_
    rw [(heq j h1).2 ω, mul_div_assoc]
    rfl
  have mZ : Measurable Z := L11b_measurable.comp mlim
  have h1 := hnl LineEnv r.Ω (lawLeft lam) r.P (fun j ω => bigger (W j ω)) Z
    (fun j => L11b_measurable.comp (mW j)) mZ (fun _ _ => L11b_nonneg _)
    (fun _ => L11b_nonneg _) hconv hmom
  have h2 : Tendsto (fun j => normExp (lawLeft lam) (fun ω => bigger (W j ω))) atTop (𝓝 κ) := by
    refine (hS.norm.comp hφ.tendsto_atTop).congr' ?_
    filter_upwards [hn.eventually_ge_atTop 1] with j hj
    have h := heq j hj
    simp only [Function.comp_apply, h.2]
    exact (L11b_normExp_div _ _ h.1).symm
  exact tendsto_nhds_unique h1 h2

end ArwHyper

#print axioms ArwHyper.L11b_holds
