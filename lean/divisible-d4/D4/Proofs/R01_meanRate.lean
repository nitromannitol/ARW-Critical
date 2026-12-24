-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
eq:meanrate (l.1344-1356).  The values of `v_b` at time `T`, integrated over a unit
ball, have a bounded expectation: `v_b(T)` is the `L¹` limit of the lattice stopping
values, which are at most the expected maximum of `(h_n - m)_+` along the walk.
The bound for the sources `γ_b([0,1] × Q)` follows from the value at time `2` and
a lower bound for the heat kernel between ages `1` and `2`.
-/
import D4.Pieces.Removal
import D4.Pieces.Walk
import D4.Pieces.Heat
import D4.Proofs.Shared.HeatSemigroup

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

variable {Ω : Type} [MeasurableSpace Ω]

private lemma R01_meanRate_nonneg {χ : ℝ → ℝ} {J : ℕ → ℝ → ℝ} {Jlim : ℝ → ℝ}
    (hJ : IsCoeff χ J Jlim) (z : ℝ) : 0 ≤ Jlim z :=
  ge_of_tendsto' ((hJ.lim_uniform |z|).tendsto_at ⟨neg_abs_le z, le_abs_self z⟩)
    fun _ => hJ.nonneg _ Nat.one_le_two_pow z

private lemma R01_meanRate_isSource {Jlim : ℝ → ℝ} (hc : Continuous Jlim) (hm : Monotone Jlim)
    (h0 : ∀ z, 0 ≤ Jlim z) (b : ℝ) : IsSource (cutSource Jlim b 0 fun _ => 0) where
  measurable := by
    have := hc.measurable
    unfold Function.uncurry cutSource
    fun_prop
  continuousOn _ := by
    unfold cutSource
    exact (by fun_prop : Continuous fun v : ℝ =>
      Real.exp (2 * (0 + 0 - v)) * Jlim (b + (0 + 0 - v))).continuousOn
  antitoneOn _ := by
    intro u _ v _ huv
    unfold cutSource
    exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) (hm (by linarith)) (h0 _)
      (Real.exp_nonneg _)
  nonneg _ _ _ := mul_nonneg (Real.exp_nonneg _) (h0 _)
  growth := ⟨Jlim b, 0, fun _ v hv => by
    rw [pow_zero, mul_one]
    unfold cutSource
    calc _ ≤ 1 * Jlim b := mul_le_mul (Real.exp_le_one_iff.2 (by linarith)) (hm (by linarith))
          (h0 _) zero_le_one
      _ = _ := one_mul _⟩

/-- A spatial integral of a solution is bounded by its value one time unit later. -/
private lemma R01_meanRate_later {μ : Measure E4} [SFinite μ] {g : E4 → ℝ → ℝ}
    (hg : Measurable (Function.uncurry g)) {v : ℝ → E4 → ℝ≥0∞} (hv : Solves μ g v)
    (x0 : E4) {t : ℝ} (B : Set E4) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hB : ∀ᵐ x ∂volume.restrict B, c ≤ ENNReal.ofReal (heatKernelBM 4 1 x0 x)) :
    c * ∫⁻ x in B, v t x ≤ v (t + 1) x0 := by
  have hS : Measurable fun p : ℝ × E4 => srcVal g p.2 (v p.1 p.2) := by
    unfold srcVal
    refine Measurable.ite (hv.1 (measurableSet_singleton ∞)) measurable_const ?_
    exact (hg.comp (measurable_snd.prodMk hv.1.ennreal_toReal)).ennreal_ofReal
  have hF : Measurable fun q : (E4 × ℝ) × E4 =>
      ENNReal.ofReal (heatKernelBM 4 (t - q.1.2) q.1.1 q.2) * srcVal g q.2 (v q.1.2 q.2) := by
    have hk : Measurable fun q : (E4 × ℝ) × E4 => heatKernelBM 4 (t - q.1.2) q.1.1 q.2 :=
      heatSemi_kernel_meas.comp (f := fun q : (E4 × ℝ) × E4 => (t - q.1.2, q.1.1, q.2))
        ((measurable_const.sub measurable_fst.snd).prodMk
          (measurable_fst.fst.prodMk measurable_snd))
    exact hk.ennreal_ofReal.mul (hS.comp (f := fun q : (E4 × ℝ) × E4 => (q.1.2, q.2))
      (measurable_fst.snd.prodMk measurable_snd))
  have hK : ∀ (s : ℝ) (y : E4),
      Measurable fun x : E4 => ENNReal.ofReal (heatKernelBM 4 s x y) := fun s y =>
    (heatSemi_kernel_meas.comp (f := fun x : E4 => (s, x, y))
      (measurable_const.prodMk (measurable_id.prodMk measurable_const))).ennreal_ofReal
  have e1 : ∫⁻ x in B, v t x = ∫⁻ r in Set.Ioo 0 t, ∫⁻ y,
      (∫⁻ x in B, ENNReal.ofReal (heatKernelBM 4 (t - r) x y)) * srcVal g y (v r y) ∂μ := by
    have h0 : ∀ x, v t x = ∫⁻ r in Set.Ioo 0 t, ∫⁻ y,
        ENNReal.ofReal (heatKernelBM 4 (t - r) x y) * srcVal g y (v r y) ∂μ := hv.2 t
    rw [lintegral_congr h0, lintegral_lintegral_swap]
    · refine lintegral_congr fun r => ?_
      rw [lintegral_lintegral_swap]
      · exact lintegral_congr fun y => lintegral_mul_const _ (hK _ y)
      · exact (hF.comp ((measurable_fst.prodMk measurable_const).prodMk
          measurable_snd)).aemeasurable
    · exact hF.lintegral_prod_right'.aemeasurable
  rw [e1, ← lintegral_const_mul' _ _ hc]
  refine le_trans ?_ (hv.2 (t + 1) x0).symm.le
  refine le_trans ?_ (lintegral_mono_set (Set.Ioo_subset_Ioo_right (by linarith : t ≤ t + 1)))
  refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_mono fun y => ?_
  rw [← mul_assoc]
  refine mul_le_mul' ?_ le_rfl
  have htr : 0 < t - r := sub_pos.2 hr.2
  calc c * ∫⁻ x in B, ENNReal.ofReal (heatKernelBM 4 (t - r) x y)
      = ∫⁻ x in B, c * ENNReal.ofReal (heatKernelBM 4 (t - r) x y) :=
        (lintegral_const_mul' _ _ hc).symm
    _ ≤ ∫⁻ x in B, ENNReal.ofReal (heatKernelBM 4 1 x0 x * heatKernelBM 4 (t - r) x y) := by
        refine lintegral_mono_ae (hB.mono fun x hx => ?_)
        rw [ENNReal.ofReal_mul (HeatPot_kernel_nonneg zero_le_one _ _)]
        exact mul_le_mul' hx le_rfl
    _ ≤ ∫⁻ x, ENNReal.ofReal (heatKernelBM 4 1 x0 x * heatKernelBM 4 (t - r) x y) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (heatKernelBM 4 (t + 1 - r) x0 y) := by
        rw [heatSemi_semigroup one_pos htr, show 1 + (t - r) = t + 1 - r by ring]

/-- A solution is finite almost everywhere and integrable on balls. -/
private lemma R01_meanRate_local (h3 : H01_finitePoints) (h4 : H02_finiteContinuous)
    {μ : Measure E4} (hμ : GoodMeasure μ) {g : E4 → ℝ → ℝ} (hg : IsSource g)
    {v : ℝ → E4 → ℝ≥0∞} (hv : Solves μ g v) (t : ℝ) (z : E4) (R : ℝ) :
    (∀ᵐ x : E4, v t x ≠ ∞) ∧ ∫⁻ x in Metric.closedBall z R, v t x ≠ ∞ := by
  have : IsLocallyFiniteMeasure μ := hμ.1
  have hfin : ∀ x, FinitePot μ x → v t x ≠ ∞ := fun x hx => (h4 μ hμ g hg v hv x hx).1 t
  refine ⟨(h3 μ hμ).1.mono hfin, ?_⟩
  obtain ⟨x0, hx0⟩ := (h3 μ hμ).1.exists
  set c : ℝ := 4 / Real.pi ^ 2 * Real.exp (-(2 * (‖x0 - z‖ + R) ^ 2)) with hc
  have hc0 : 0 < c := by
    have := Real.pi_pos
    positivity
  have hB : ∀ᵐ x ∂volume.restrict (Metric.closedBall z R),
      ENNReal.ofReal c ≤ ENNReal.ofReal (heatKernelBM 4 1 x0 x) := by
    refine (ae_restrict_mem Metric.isClosed_closedBall.measurableSet).mono fun x hx => ?_
    refine ENNReal.ofReal_le_ofReal ?_
    rw [HeatPot_kernel_eq one_pos, one_pow, inv_one, mul_one, div_one, hc]
    have hd : ‖x0 - x‖ ≤ ‖x0 - z‖ + R := by
      refine (norm_sub_le_norm_sub_add_norm_sub x0 z x).trans (add_le_add le_rfl ?_)
      rw [← dist_eq_norm, dist_comm]
      exact hx
    have := pow_le_pow_left₀ (norm_nonneg _) hd 2
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  have key := R01_meanRate_later hg.measurable hv x0 (t := t) (Metric.closedBall z R)
    ENNReal.ofReal_ne_top hB
  intro htop
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc0).ne'] at key
  exact (h4 μ hμ g hg v hv x0 hx0).1 (t + 1) (top_le_iff.1 key)

/-- The stopping value is at most the expectation of any bound for the payoff
along the path up to time `j`. -/
private lemma R01_meanRate_sval (H : Z4 → ℝ) (hH : ∀ y, 0 ≤ H y) (j : ℕ) (x : Z4)
    (M : (ℕ → Z4) → ℝ≥0∞) (hM : ∀ X : ℕ → Z4, ∀ i ≤ j, ENNReal.ofReal (H (X i)) ≤ M X) :
    ENNReal.ofReal (Sval H j x) ≤ ∫⁻ X, M X ∂Sandpile.walkLaw 4 x := by
  by_cases htop : ∫⁻ X, M X ∂Sandpile.walkLaw 4 x = ∞
  · rw [htop]
    exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal htop]
  unfold Sval Sandpile.stoppingSup
  refine Real.sSup_le ?_ ENNReal.toReal_nonneg
  rintro a ⟨τ, _, hτ, rfl⟩
  rw [← ENNReal.ofReal_le_iff_le_toReal htop]
  by_cases hi : Integrable (fun X => H (X (τ X))) (Sandpile.walkLaw 4 x)
  · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => hH _)]
    exact lintegral_mono fun X => hM X _ (hτ X)
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact zero_le

/-- An exponential tail gives a bounded mean. -/
private lemma R01_meanRate_tail {α : Type} [MeasurableSpace α] (ρ : Measure α)
    [IsProbabilityMeasure ρ] (f : α → ℝ) (hf : Measurable f) {C c : ℝ} (hc : 0 < c)
    (h : ∀ B : ℝ, 1 ≤ B → ρ {a | B < f a} ≤ ENNReal.ofReal (C * Real.exp (-c * B))) :
    ∫⁻ a, ENNReal.ofReal (f a) ∂ρ ≤ ENNReal.ofReal (1 + |C| / c) := by
  have e : ∫⁻ a, ENNReal.ofReal (f a) ∂ρ = ∫⁻ t in Set.Ioi 0, ρ {a | t < max (f a) 0} := by
    rw [← lintegral_eq_lintegral_meas_lt ρ (ae_of_all _ fun a => le_max_right (f a) 0)
      (hf.max measurable_const).aemeasurable]
    refine lintegral_congr fun a => ?_
    rcases le_total 0 (f a) with h0 | h0
    · rw [max_eq_left h0]
    · rw [max_eq_right h0, ENNReal.ofReal_of_nonpos h0, ENNReal.ofReal_zero]
  have hint : IntegrableOn (fun t : ℝ => |C| * Real.exp (-c * t)) (Set.Ioi 1) :=
    (exp_neg_integrableOn_Ioi 1 hc).const_mul _
  have htail : ∫⁻ t in Set.Ioi (1 : ℝ), ρ {a | t < max (f a) 0} ≤ ENNReal.ofReal (|C| / c) := by
    calc ∫⁻ t in Set.Ioi (1 : ℝ), ρ {a | t < max (f a) 0}
        ≤ ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (|C| * Real.exp (-c * t)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
          have ht1 : (1 : ℝ) < t := ht
          have es : {a | t < max (f a) 0} = {a | t < f a} := by
            ext a
            change t < max (f a) 0 ↔ t < f a
            refine ⟨fun h' => ?_, fun h' => lt_of_lt_of_le h' (le_max_left _ _)⟩
            rcases lt_max_iff.1 h' with h'' | h''
            · exact h''
            · linarith
          rw [es]
          exact (h t ht1.le).trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_nonneg _)))
      _ = ENNReal.ofReal (∫ t in Set.Ioi (1 : ℝ), |C| * Real.exp (-c * t)) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (ae_of_all _ fun t => by positivity)).symm
      _ ≤ ENNReal.ofReal (|C| / c) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hc), neg_div_neg_eq,
            mul_one, mul_div_assoc']
          refine div_le_div_of_nonneg_right ?_ hc.le
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 (by linarith))
  have hhead : ∫⁻ t in Set.Ioc (0 : ℝ) 1, ρ {a | t < max (f a) 0} ≤ 1 := by
    refine (lintegral_mono fun t => prob_le_one).trans ?_
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
  rw [e, ← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ),
    lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl),
    ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
  exact add_le_add hhead htail

private lemma R01_meanRate_walkProb (x : Z4) :
    IsProbabilityMeasure (Sandpile.walkLaw 4 x) := by
  have : IsProbabilityMeasure (Sandpile.stepLaw 4) := by
    constructor
    simp only [Sandpile.stepLaw, LatticeProb.instructionLaw, Measure.smul_apply,
      Measure.coe_finsetSum, Finset.sum_apply, Measure.coe_add, Pi.add_apply, measure_univ,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
    have h8 : (((4 : ℕ) : ℝ≥0∞) * (1 + 1)) = 2 * ((4 : ℕ) : ℝ≥0∞) := by norm_num
    rw [h8]
    exact ENNReal.inv_mul_cancel (by norm_num)
      (ENNReal.mul_ne_top (by norm_num) (by norm_num))
  unfold Sandpile.walkLaw
  infer_instance

/-- A bound for the lattice pairings, from the tail of the maximum along the walk. -/
private lemma R01_meanRate_pairing {P : Measure Ω} [IsProbabilityMeasure P]
    (h : ℝ → Z4 → Ω → ℝ) (hm : ∀ s x, Measurable (h s x)) {N n m C c : ℝ} (hc : 0 < c)
    (j : ℕ) (H : Ω → Z4 → ℝ) (hH0 : ∀ ω y, 0 ≤ H ω y)
    (hH : ∀ ω y, H ω y ≤ max (h n y ω - m) 0)
    (hW : ∀ x0 : Z4, ∀ B : ℝ, 1 ≤ B →
      jointLaw x0 P {p | ∃ i ≤ j, B < h n (p.1 i) p.2 - m} ≤
        ENNReal.ofReal (C * Real.exp (-c * B)))
    (φ : E4 → ℝ) (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x) :
    ∫⁻ ω, ENNReal.ofReal (latticePairing N (fun x => Sval (H ω) j x) φ) ∂P ≤
      ENNReal.ofReal (1 + |C| / c) * ∫⁻ z, ENNReal.ofReal (φ z) := by
  have hne : (Finset.range (j + 1)).Nonempty := Finset.nonempty_range_add_one
  set f : (ℕ → Z4) × Ω → ℝ :=
    fun p => (Finset.range (j + 1)).sup' hne (fun i => h n (p.1 i) p.2 - m) with hf
  have hfm : Measurable f := by
    have h0 : Measurable fun q : Z4 × Ω => h n q.1 q.2 :=
      measurable_from_prod_countable_right fun x => hm n x
    have h1 : ∀ i ∈ Finset.range (j + 1),
        Measurable fun p : (ℕ → Z4) × Ω => h n (p.1 i) p.2 - m := fun i _ =>
      (h0.comp (f := fun p : (ℕ → Z4) × Ω => (p.1 i, p.2))
        (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)).sub
        measurable_const
    have h2 := Finset.measurable_sup' hne h1
    have e : f = (Finset.range (j + 1)).sup' hne
        (fun i (p : (ℕ → Z4) × Ω) => h n (p.1 i) p.2 - m) := by
      funext p
      rw [Finset.sup'_apply]
    rw [e]
    exact h2
  have hfm' : Measurable fun p => ENNReal.ofReal (f p) := hfm.ennreal_ofReal
  have hwp := R01_meanRate_walkProb
  set G : Z4 × Ω → ℝ≥0∞ :=
    fun q => ∫⁻ X, ENNReal.ofReal (f (X, q.2)) ∂Sandpile.walkLaw 4 q.1 with hG
  have : ∀ x, IsProbabilityMeasure (Sandpile.walkLaw 4 x) := hwp
  have hGm : Measurable G :=
    measurable_from_prod_countable_right fun x =>
      Measurable.lintegral_prod_left' (μ := Sandpile.walkLaw 4 x) hfm'
  have hGle : ∀ x, ∫⁻ ω, G (x, ω) ∂P ≤ ENNReal.ofReal (1 + |C| / c) := by
    intro x
    have e : ∫⁻ ω, G (x, ω) ∂P = ∫⁻ p, ENNReal.ofReal (f p) ∂jointLaw x P := by
      unfold jointLaw
      exact (lintegral_prod_symm (μ := Sandpile.walkLaw 4 x) (ν := P) _ hfm'.aemeasurable).symm
    rw [e]
    have : IsProbabilityMeasure (jointLaw x P) := by unfold jointLaw; infer_instance
    refine R01_meanRate_tail _ f hfm hc fun B hB => ?_
    have es : {p | B < f p} = {p | ∃ i ≤ j, B < h n (p.1 i) p.2 - m} := by
      ext p
      simp [hf, Finset.lt_sup'_iff, Finset.mem_range]
    rw [es]
    exact hW x B hB
  have hpt : ∀ ω x, ENNReal.ofReal (Sval (H ω) j x) ≤ G (x, ω) := by
    intro ω x
    refine R01_meanRate_sval (H ω) (hH0 ω) j x _ fun X i hi => ?_
    refine ENNReal.ofReal_le_ofReal_iff'.2 ?_
    have h1 : h n (X i) ω - m ≤ f (X, ω) :=
      Finset.le_sup' (fun i => h n (X i) ω - m) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    rcases le_total (h n (X i) ω - m) 0 with h2 | h2
    · exact Or.inr ((hH ω (X i)).trans (max_le h2 le_rfl))
    · exact Or.inl ((hH ω (X i)).trans (max_le h1 (h2.trans h1)))
  set cl : E4 → Z4 := fun z i => ⌊N * z i⌋ with hcl
  have hclm : Measurable cl := Measurable.of_eval fun i =>
    ((by fun_prop : Continuous fun z : E4 => z i).measurable.const_mul N).floor
  have hjm : Measurable fun q : Ω × E4 => G (cl q.2, q.1) * ENNReal.ofReal (φ q.2) :=
    (hGm.comp ((hclm.comp measurable_snd).prodMk measurable_fst)).mul
      (hφ.comp measurable_snd).ennreal_ofReal
  have hb : ∀ ω, ENNReal.ofReal (latticePairing N (fun x => Sval (H ω) j x) φ) ≤
      ∫⁻ z, G (cl z, ω) * ENNReal.ofReal (φ z) := by
    intro ω
    have h0 : ∀ x, 0 ≤ Sval (H ω) j x := fun x => by
      unfold Sval Sandpile.stoppingSup
      refine Real.sSup_nonneg ?_
      rintro a ⟨τ, _, _, rfl⟩
      exact integral_nonneg fun _ => hH0 _ _
    have h1 : ∀ z, 0 ≤ Sval (H ω) j (cl z) * φ z := fun z => mul_nonneg (h0 _) (hφ0 z)
    change ENNReal.ofReal (∫ z, Sval (H ω) j (cl z) * φ z) ≤ _
    have h2 : ENNReal.ofReal (∫ z, Sval (H ω) j (cl z) * φ z) ≤
        ∫⁻ z, ENNReal.ofReal (Sval (H ω) j (cl z) * φ z) := by
      by_cases hi : Integrable fun z => Sval (H ω) j (cl z) * φ z
      · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h1)]
      · rw [integral_undef hi, ENNReal.ofReal_zero]
        exact zero_le
    refine h2.trans (lintegral_mono fun z => ?_)
    rw [ENNReal.ofReal_mul (h0 _)]
    exact mul_le_mul' (hpt ω _) le_rfl
  calc _ ≤ ∫⁻ ω, ∫⁻ z, G (cl z, ω) * ENNReal.ofReal (φ z) ∂volume ∂P := lintegral_mono hb
    _ = ∫⁻ z, ∫⁻ ω, G (cl z, ω) * ENNReal.ofReal (φ z) ∂P :=
        lintegral_lintegral_swap hjm.aemeasurable
    _ ≤ ∫⁻ z, ENNReal.ofReal (1 + |C| / c) * ENNReal.ofReal (φ z) := by
        refine lintegral_mono fun z => ?_
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul' (hGle _) le_rfl
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- A bound for the positive parts passes to an `L¹` limit. -/
private lemma R01_meanRate_limit {P : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (h : TendstoL1 P f g) (h0 : ∀ ω, 0 ≤ g ω) {A : ℝ≥0∞} (hA : A ≠ ∞)
    (hf : ∀ᶠ k in atTop, ∫⁻ ω, ENNReal.ofReal (f k ω) ∂P ≤ A) :
    ∫⁻ ω, ENNReal.ofReal (g ω) ∂P ≤ A := by
  obtain ⟨hfi, hgi, hlim⟩ := h
  rw [← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ h0),
    ENNReal.ofReal_le_iff_le_toReal hA]
  have ht := tendsto_integral_of_L1' g (Eventually.of_forall hfi) hlim
  refine le_of_tendsto ht (hf.mono fun k hk => ?_)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hfi k)]
  exact (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono hA hk)

/-- The values at time `T`, integrated over a unit ball, have a bounded mean. -/
private lemma R01_meanRate_value (h1 : W07_walkmax) (h2 : H04_unique) (h3 : H01_finitePoints)
    (h4 : H02_finiteContinuous) (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) (J : ℕ → ℝ → ℝ)
    (Jlim : ℝ → ℝ) (hJ : IsCoeff χ J Jlim) (hE : EvolutionLimit χ Jlim) {T : ℝ} (hT : 0 < T) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Nk : ℕ → ℝ) (h : ℕ → ℝ → Z4 → Ω → ℝ) (Fl : ℕ → Z4 → Ω → ℝ) (X : ℝ≥0 → E4 → Ω → ℝ)
      (F : E4 → Ω → ℝ) (Xlim : (E4 → ℝ) → Ω → ℝ) (D : ℕ → Ω → Measure E4),
      CData χ Nk P h Fl X F Xlim D → ∀ v : ℕ → Ω → ℝ → E4 → ℝ≥0∞,
      Sols P D (fun b _ => cutSource Jlim b 0 fun _ => 0) v →
      ∀ b : ℕ, 1 ≤ b → ∀ c0 : E4,
        ∫⁻ ω, (∫⁻ x in Metric.closedBall c0 1, v b ω T x) ∂P ≤ A := by
  obtain ⟨C, c, hc, hW⟩ := h1 χ hχ T hT
  let f0 : ContDiffBump (0 : E4) := ⟨1, 2, one_pos, one_lt_two⟩
  have hI : ∫⁻ z : E4, ENNReal.ofReal (f0 z) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal f0.integrable (ae_of_all _ fun _ => f0.nonneg)]
    exact ENNReal.ofReal_ne_top
  refine ⟨ENNReal.ofReal (1 + |C| / c) * ∫⁻ z : E4, ENNReal.ofReal (f0 z),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI, ?_⟩
  intro Ω _ P _ Nk h Fl X F Xlim D hD v hv b hb c0
  set φ : E4 → ℝ := fun x => f0 (x - c0) with hφ
  have hφc : Continuous φ := f0.continuous.comp (continuous_id.sub continuous_const)
  have hφ0 : ∀ x, 0 ≤ φ x := fun _ => f0.nonneg
  have htest : IsTestFn Set.univ φ :=
    ⟨f0.contDiff.comp (contDiff_id.sub contDiff_const),
      f0.hasCompactSupport.comp_homeomorph (Homeomorph.subRight c0), Set.subset_univ _⟩
  have hIφ : ∫⁻ z, ENNReal.ofReal (φ z) = ∫⁻ z : E4, ENNReal.ofReal (f0 z) :=
    lintegral_sub_right_eq_self (fun z => ENNReal.ofReal (f0 z)) c0
  have hev : EvData χ Nk P h Fl X F Xlim b (D b) 0 (fun _ _ _ => 0) (fun _ _ => 0) :=
    { coupling := hD.coupling
      one_le_b := hb
      barrier := hD.barrier b hb
      good := hD.good.mono fun _ hω => hω b hb
      measurable_fN := fun _ _ => measurable_const
      measurable_f := measurable_const
      continuous_f := fun _ => continuous_const
      bound_fN := fun _ _ _ => by simp
      bound_f := fun _ _ => by simp
      tendsto_f := ae_of_all _ fun _ _ _ _ hε =>
        Eventually.of_forall fun _ _ _ => by simpa using hε.le }
  obtain ⟨w, _, hws, hwt⟩ := hE Ω P Nk h Fl X F Xlim b (D b) 0 _ _ hev 0 T le_rfl hT
  have hsrc : IsSource (cutSource Jlim (b : ℝ) 0 fun _ => 0) :=
    R01_meanRate_isSource hJ.lim_continuous hJ.lim_monotone (R01_meanRate_nonneg hJ) _
  have hL := hwt φ htest
  set g : Ω → ℝ := fun ω => ∫ x, (w ω T x).toReal * φ x with hg
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω =>
    integral_nonneg fun x => mul_nonneg ENNReal.toReal_nonneg (hφ0 x)
  have hbound : ∫⁻ ω, ENNReal.ofReal (g ω) ∂P ≤
      ENNReal.ofReal (1 + |C| / c) * ∫⁻ z : E4, ENNReal.ofReal (f0 z) := by
    refine R01_meanRate_limit hL hg0 (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI) ?_
    filter_upwards [hD.coupling.large.eventually hW] with k hk
    obtain hk := hk Ω P (h k) (Fl k) (hD.coupling.lattice k)
    rw [← hIφ]
    refine R01_meanRate_pairing (h k) (hD.coupling.lattice k).measurable_h hc
      (n := Vsc χ (Nk k)) (m := mlat (Vsc χ (Nk k))) (C := C) _ _ (fun ω y => ?_)
      (fun ω y => ?_) (fun x0 B hB => (hk x0 B hB).2) φ hφc.measurable hφ0
    · unfold evPay payoff
      split
      · exact le_max_right _ _
      · exact le_rfl
    · unfold evPay payoff
      split
      · exact le_of_eq (by simp)
      · exact le_max_right _ _
  refine le_trans (lintegral_mono_ae ?_) hbound
  filter_upwards [hws, (hv b hb).2, hD.good] with ω hw hvω hgood
  have hμ : GoodMeasure (D b ω) := hgood b hb
  have he : w ω = v b ω := h2 (D b ω) hμ _ hsrc _ _ hw hvω
  obtain ⟨hae, _⟩ := R01_meanRate_local h3 h4 hμ hsrc hvω T c0 1
  obtain ⟨_, hball⟩ := R01_meanRate_local h3 h4 hμ hsrc hvω T c0 2
  have hmv : Measurable fun x => v b ω T x :=
    hvω.1.comp (measurable_const.prodMk measurable_id)
  have hle : ∀ x, ENNReal.ofReal ((v b ω T x).toReal * φ x) ≤
      (Metric.closedBall c0 2).indicator (fun x => v b ω T x) x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall c0 2
    · rw [Set.indicator_of_mem hx]
      refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_toReal_le
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg f0.le_one
    · have h0 : φ x = 0 := by
        refine f0.zero_of_le_dist ?_
        rw [dist_zero_right, ← dist_eq_norm]
        exact (not_le.1 hx).le
      rw [h0, mul_zero, ENNReal.ofReal_zero]
      exact zero_le
  have hint : Integrable fun x => (v b ω T x).toReal * φ x := by
    refine ⟨(hmv.ennreal_toReal.mul hφc.measurable).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun x => mul_nonneg ENNReal.toReal_nonneg (hφ0 x))]
    refine lt_of_le_of_lt (lintegral_mono hle) ?_
    rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet]
    exact hball.lt_top
  rw [hg]
  dsimp only
  rw [he, ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun x => mul_nonneg ENNReal.toReal_nonneg (hφ0 x))]
  refine le_trans ?_ (setLIntegral_le_lintegral (Metric.closedBall c0 1) _)
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae hae,
    ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with x hx hxb
  have h1 : φ x = 1 := by
    refine f0.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
    exact hxb
  rw [h1, mul_one, ENNReal.ofReal_toReal hx]

theorem R01_meanRate_holds (h1 : W07_walkmax) (h2 : H04_unique) (h3 : H01_finitePoints)
    (h4 : H02_finiteContinuous) : R01_meanRate := by
  intro χ hχ J Jlim hJ hE
  obtain ⟨A1, hA1, H1⟩ := R01_meanRate_value h1 h2 h3 h4 χ hχ J Jlim hJ hE one_pos
  obtain ⟨A2, hA2, H2⟩ := R01_meanRate_value h1 h2 h3 h4 χ hχ J Jlim hJ hE two_pos
  set c0 : ℝ := 1 / Real.pi ^ 2 * Real.exp (-8) with hc0
  have hc0p : 0 < c0 := by
    have := Real.pi_pos
    positivity
  set κ : ℝ≥0∞ := ENNReal.ofReal c0 * volume (Metric.closedBall (0 : E4) (1 / 2)) with hκ
  have hκ0 : κ ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.2 hc0p).ne'
    (Metric.measure_closedBall_pos volume _ (by norm_num)).ne'
  have hκt : κ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
  refine ⟨A1 + κ⁻¹ * A2, ENNReal.add_ne_top.2
    ⟨hA1, ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hκ0) hA2⟩, ?_⟩
  intro Ω _ P _ Nk h Fl X F Xlim D hD v hv b hb z
  set m : E4 := z + WithLp.toLp 2 (fun _ : Fin 4 => (1 / 2 : ℝ)) with hm
  have hmi : ∀ i, m i = z i + 1 / 2 := fun i => by simp [hm]
  have hbox : unitBox z ⊆ Metric.closedBall m 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_le_one]
    have h0 : ∀ i, ‖(x - m) i‖ ^ 2 ≤ 1 / 4 := by
      intro i
      have h1 := (hx i).1
      have h2 := (hx i).2
      rw [PiLp.sub_apply, hmi, Real.norm_eq_abs, sq_abs]
      nlinarith
    refine (Finset.sum_le_sum fun i _ => h0 i).trans ?_
    norm_num
  have hball : Metric.closedBall m (1 / 2) ⊆ unitBox z := by
    intro x hx i
    have h0 : ‖(x - m) i‖ ≤ 1 / 2 := by
      refine (PiLp.norm_apply_le (x - m) i).trans ?_
      rw [← dist_eq_norm]
      exact hx
    rw [PiLp.sub_apply, hmi, Real.norm_eq_abs, abs_le] at h0
    constructor <;> linarith [h0.1, h0.2]
  have hbm : MeasurableSet (unitBox z) := by
    have e : unitBox z = ⋂ i, (fun x : E4 => x i) ⁻¹' Set.Icc (z i) (z i + 1) := by
      ext x
      simp [unitBox]
    rw [e]
    exact MeasurableSet.iInter fun i =>
      (by fun_prop : Continuous fun x : E4 => x i).measurable measurableSet_Icc
  constructor
  · refine le_trans (lintegral_mono fun ω => lintegral_mono_set hbox) ?_
    exact (H1 Ω P Nk h Fl X F Xlim D hD v hv b hb m).trans le_self_add
  · refine le_trans ?_ le_add_self
    have hpt : ∀ᵐ ω ∂P, (∫⁻ r in Set.Ioo (0 : ℝ) 1, ∫⁻ y in unitBox z,
          srcVal (cutSource Jlim b 0 fun _ => 0) y (v b ω r y) ∂D b ω) ≤
        κ⁻¹ * ∫⁻ x in Metric.closedBall m 1, v b ω 2 x := by
      filter_upwards [(hv b hb).2] with ω hvω
      set Γ := ∫⁻ r in Set.Ioo (0 : ℝ) 1, ∫⁻ y in unitBox z,
        srcVal (cutSource Jlim b 0 fun _ => 0) y (v b ω r y) ∂D b ω with hΓ
      have hx : ∀ x ∈ Metric.closedBall m (1 / 2), ENNReal.ofReal c0 * Γ ≤ v b ω 2 x := by
        intro x hx
        rw [hvω.2 2 x, hΓ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine le_trans ?_ (lintegral_mono_set
          (Set.Ioo_subset_Ioo_right (by norm_num : (1 : ℝ) ≤ 2)))
        refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine le_trans ?_ (setLIntegral_le_lintegral (unitBox z) _)
        refine setLIntegral_mono' hbm fun y hy => ?_
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        have hs1 : 1 ≤ 2 - r := by linarith [hr.2]
        have hs2 : 2 - r ≤ 2 := by linarith [hr.1]
        have hd : ‖x - y‖ ≤ 2 := by
          have h1 : dist x m ≤ 1 / 2 := hx
          have h2 : dist y m ≤ 1 := hbox hy
          rw [← dist_eq_norm]
          have := dist_triangle_right x y m
          linarith
        rw [HeatPot_kernel_eq (by linarith : (0 : ℝ) < 2 - r), hc0]
        have e1 : (1 : ℝ) / Real.pi ^ 2 = 4 / Real.pi ^ 2 * (1 / 4) := by ring
        rw [e1]
        refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _) (by positivity)
        · rw [one_div]
          refine inv_anti₀ (by positivity) ?_
          nlinarith
        · have h3 : ‖x - y‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (x - y)]
          have h4 : 2 * ‖x - y‖ ^ 2 / (2 - r) ≤ 8 := by
            rw [div_le_iff₀ (by linarith)]
            nlinarith
          linarith
      have hint : κ * Γ ≤ ∫⁻ x in Metric.closedBall m 1, v b ω 2 x := by
        refine le_trans ?_ (lintegral_mono_set (Metric.closedBall_subset_closedBall
          (by norm_num : (1 / 2 : ℝ) ≤ 1)))
        refine le_trans ?_ (setLIntegral_mono' Metric.isClosed_closedBall.measurableSet hx)
        rw [setLIntegral_const, hκ, Measure.addHaar_closedBall_center volume m (1 / 2),
          mul_right_comm]
      calc Γ = κ⁻¹ * (κ * Γ) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hκ0 hκt, one_mul]
        _ ≤ _ := mul_le_mul' le_rfl hint
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hκ0)]
    exact mul_le_mul' le_rfl (H2 Ω P Nk h Fl X F Xlim D hD v hv b hb m)

end D4
