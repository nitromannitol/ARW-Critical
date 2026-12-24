import PairedD1.Common.ModelMeasure
import PairedD1.Variance.Statements

/-! # The variance of `Y` as a sum over the steps of the martingale -/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace ArwHyper.Variance

-- the two maps are used only through their measurability
attribute [local irreducible] MapData.ev glue

/-- Join of a part of length `t` and a part of length `l`, either of which may be empty. -/
private noncomputable def SumPiece_J (t l : ℚ) (p r : MapData) : MapData :=
  if t = 0 then r else if l = 0 then p else glue p r

private lemma SumPiece_measJ (hg : GlueMeasurableStmt) (t l : ℚ) :
    Measurable fun x : MapData × MapData => SumPiece_J t l x.1 x.2 := by
  unfold SumPiece_J
  split_ifs
  · exact measurable_snd
  · exact measurable_fst
  · exact hg

private lemma SumPiece_prob {μ : ℚ → Measure MapData} (hL : Laws μ) {t : ℚ} (ht : 0 ≤ t) :
    IsProbabilityMeasure (lawAt μ t) := by
  unfold lawAt
  split_ifs with h
  · infer_instance
  · exact hL.prob t (lt_of_le_of_ne ht (Ne.symm h))

private lemma SumPiece_lawAt_ne (μ : ℚ → Measure MapData) {t : ℚ} (ht : t ≠ 0) :
    lawAt μ t = μ t := by
  unfold lawAt
  rw [ite_eq_right ht]

private lemma SumPiece_law {μ : ℚ → Measure MapData} (hL : Laws μ) {a b : ℚ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    lawAt μ (a + b)
      = ((lawAt μ a).prod (lawAt μ b)).map fun x => SumPiece_J a b x.1 x.2 := by
  have := SumPiece_prob hL ha
  have := SumPiece_prob hL hb
  by_cases ha0 : a = 0
  · have : (fun x : MapData × MapData => SumPiece_J a b x.1 x.2) = Prod.snd := by
      funext x
      simp [SumPiece_J, ha0]
    rw [this, Measure.map_snd_prod, measure_univ, one_smul, ha0, zero_add]
  by_cases hb0 : b = 0
  · have : (fun x : MapData × MapData => SumPiece_J a b x.1 x.2) = Prod.fst := by
      funext x
      simp [SumPiece_J, ha0, hb0]
    rw [this, Measure.map_fst_prod, measure_univ, one_smul, hb0, add_zero]
  have : (fun x : MapData × MapData => SumPiece_J a b x.1 x.2)
      = fun x => glue x.1 x.2 := by
    funext x
    simp [SumPiece_J, ha0, hb0]
  have hab : a + b ≠ 0 := by
    have : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    exact ne_of_gt (by linarith)
  rw [this, SumPiece_lawAt_ne μ hab, SumPiece_lawAt_ne μ ha0, SumPiece_lawAt_ne μ hb0]
  exact hL.glued a b (lt_of_le_of_ne ha (Ne.symm ha0)) (lt_of_le_of_ne hb (Ne.symm hb0))

private lemma SumPiece_assoc {μ : ℚ → Measure MapData} (hL : Laws μ) {a b c : ℚ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∀ᵐ x ∂(lawAt μ a).prod ((lawAt μ b).prod (lawAt μ c)),
      SumPiece_J (a + b) c (SumPiece_J a b x.1 x.2.1) x.2.2
        = SumPiece_J a (b + c) x.1 (SumPiece_J b c x.2.1 x.2.2) := by
  by_cases ha0 : a = 0
  · exact ae_of_all _ fun x => by simp [SumPiece_J, ha0]
  by_cases hb0 : b = 0
  · exact ae_of_all _ fun x => by simp [SumPiece_J, ha0, hb0]
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hab : a + b ≠ 0 := ne_of_gt (by linarith)
  have hbc : b + c ≠ 0 := ne_of_gt (by linarith)
  by_cases hc0 : c = 0
  · exact ae_of_all _ fun x => by simp [SumPiece_J, ha0, hb0, hc0, hab]
  have hc' : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  rw [SumPiece_lawAt_ne μ ha0, SumPiece_lawAt_ne μ hb0, SumPiece_lawAt_ne μ hc0]
  filter_upwards [hL.assoc a b c ha' hb' hc'] with x hx
  simpa [SumPiece_J, ha0, hb0, hc0, hab, hbc] using hx

/-! ### `Y` is measurable and square integrable -/

private lemma SumPiece_meas_ev (hev : EvMeasurableStmt) :
    Measurable fun p : MapData × (ℝ × ℝ) => (p.1.ev p.2.1 p.2.2).2 :=
  measurable_snd.comp hev

private lemma SumPiece_measY (hev : EvMeasurableStmt) (δ : ℝ) : Measurable (Yof δ) := by
  have h1 : Measurable fun p : (MapData × ℝ) × ℝ => (p.1.1.ev p.1.2 p.2).2 :=
    (SumPiece_meas_ev hev).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have h2 : StronglyMeasurable fun q : MapData × ℝ =>
      ∫ c in Set.Icc 0 δ, (q.1.ev q.2 c).2 :=
    h1.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Icc 0 δ))
  have h3 : StronglyMeasurable fun d : MapData =>
      ∫ a in Set.Icc 0 δ, ∫ c in Set.Icc 0 δ, (d.ev a c).2 :=
    h2.integral_prod_right' (ν := volume.restrict (Set.Icc 0 δ))
  exact h3.measurable.const_mul _

private lemma SumPiece_jensen {α : Type*} [MeasurableSpace α] (ν : Measure α) (f : α → ℝ≥0∞)
    (hf : AEMeasurable f ν) :
    (∫⁻ x, f x ∂ν) ^ 2 ≤ ν Set.univ * ∫⁻ x, f x ^ 2 ∂ν := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hf
    (g := fun _ => (1 : ℝ≥0∞)) aemeasurable_const
  simp only [Pi.mul_apply, mul_one, lintegral_const, ENNReal.rpow_two] at h
  have hr : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    intro x
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h2 := pow_le_pow_left' h 2
  rw [mul_pow, hr, hr] at h2
  rw [one_pow, one_mul, mul_comm] at h2
  exact h2

private lemma SumPiece_memY (hev : EvMeasurableStmt) {μ : ℚ → Measure MapData} (hL : Laws μ)
    {δ : ℝ} {T : ℚ} (hT : 0 < T) : MemLp (Yof δ) 2 (μ T) := by
  have := hL.prob T hT
  have hmY := SumPiece_measY hev δ
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hmY.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  set I : Set ℝ := Set.Icc 0 δ with hI
  set ν : Measure (ℝ × ℝ) := (volume.restrict I).prod (volume.restrict I) with hν
  have : IsFiniteMeasure (volume.restrict I) :=
    ⟨by rw [Measure.restrict_apply_univ, hI]; exact measure_Icc_lt_top⟩
  have hmF := SumPiece_meas_ev hev
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  obtain ⟨C, hC⟩ := hL.moments 1
  -- the second moment of one value, uniformly on the square
  set B : ℝ≥0∞ := ENNReal.ofReal (4 * T) * C + ENNReal.ofReal (2 * (δ / T) ^ 2) with hB
  have hBtop : B ≠ ⊤ :=
    ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top, ENNReal.ofReal_ne_top⟩
  have hsq : ∀ x ∈ I ×ˢ I, ∫⁻ d, ‖(d.ev x.1 x.2).2‖ₑ ^ 2 ∂μ T ≤ B := by
    intro x hx
    have hx1 := Set.mem_Icc.1 (Set.mem_prod.1 hx).1
    have hx2 := Set.mem_Icc.1 (Set.mem_prod.1 hx).2
    have hpt : ∀ d : MapData, ‖(d.ev x.1 x.2).2‖ₑ ^ 2
        ≤ ENNReal.ofReal (4 * T)
            * ENNReal.ofReal (Real.exp (1 * bigger (residD T d x.1 x.2) / Real.sqrt T))
          + ENNReal.ofReal (2 * (δ / T) ^ 2) := by
      intro d
      set w : ℝ := bigger (residD T d x.1 x.2) with hw
      have hw0 : 0 ≤ w := le_trans (abs_nonneg _) (le_max_left _ _)
      have hw2 : |(d.ev x.1 x.2).2 - (x.2 - x.1) / T| ≤ w := by
        rw [hw]
        exact le_max_right _ _
      have hc : |(x.2 - x.1) / (T : ℝ)| ≤ δ / T := by
        rw [abs_div, abs_of_pos hT']
        refine div_le_div_of_nonneg_right ?_ hT'.le
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      have habs : |(d.ev x.1 x.2).2| ≤ w + δ / T := by
        have := abs_sub_abs_le_abs_sub (d.ev x.1 x.2).2 ((x.2 - x.1) / (T : ℝ))
        linarith
      have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT'
      have hexp := Real.quadratic_le_exp_of_nonneg (div_nonneg hw0 hs.le)
      have hwT : w ^ 2 ≤ 2 * T * Real.exp (w / Real.sqrt T) := by
        have h1 : (w / Real.sqrt T) ^ 2 = w ^ 2 / T := by
          rw [div_pow, Real.sq_sqrt hT'.le]
        have h2 : w ^ 2 / T ≤ 2 * Real.exp (w / Real.sqrt T) := by
          have h3 : 0 ≤ w / Real.sqrt T := div_nonneg hw0 hs.le
          linarith [h1]
        rw [div_le_iff₀ hT'] at h2
        linarith
      have hreal : (d.ev x.1 x.2).2 ^ 2
          ≤ 4 * T * Real.exp (w / Real.sqrt T) + 2 * (δ / T) ^ 2 := by
        have h1 : (d.ev x.1 x.2).2 ^ 2 ≤ (w + δ / T) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        nlinarith [sq_nonneg (w - δ / T)]
      rw [one_mul, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs,
        sq_abs, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal hreal
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact add_le_add (mul_le_mul_right (hC T hT x.1 x.2) _) le_rfl
  have hae : ∀ᵐ x ∂ν, x ∈ I ×ˢ I := by
    rw [hν, Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  set k : ℝ≥0∞ := ‖(δ ^ 2)⁻¹‖ₑ with hk
  have hY : ∀ d : MapData, ‖Yof δ d‖ₑ ≤ k * ∫⁻ x, ‖(d.ev x.1 x.2).2‖ₑ ∂ν := by
    intro d
    have hmd : Measurable fun x : ℝ × ℝ => ‖(d.ev x.1 x.2).2‖ₑ :=
      (hmF.comp (measurable_const.prodMk measurable_id)).enorm
    unfold Yof
    rw [enorm_mul, ← hk, hν, lintegral_prod _ hmd.aemeasurable, ← hI]
    refine mul_le_mul_right ?_ _
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun a => ?_)
    exact enorm_integral_le_lintegral_enorm _
  have hY2 : ∀ d : MapData, ‖Yof δ d‖ₑ ^ 2
      ≤ k ^ 2 * ν Set.univ * ∫⁻ x, ‖(d.ev x.1 x.2).2‖ₑ ^ 2 ∂ν := by
    intro d
    have hmd : Measurable fun x : ℝ × ℝ => ‖(d.ev x.1 x.2).2‖ₑ :=
      (hmF.comp (measurable_const.prodMk measurable_id)).enorm
    refine (pow_le_pow_left' (hY d) 2).trans ?_
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_right (SumPiece_jensen ν _ hmd.aemeasurable) _
  have hm2 : Measurable fun p : MapData × (ℝ × ℝ) => ‖(p.1.ev p.2.1 p.2.2).2‖ₑ ^ 2 :=
    hmF.enorm.pow_const 2
  have hkν : k ^ 2 * ν Set.univ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top enorm_ne_top) (measure_ne_top _ _)
  refine lt_of_le_of_lt (lintegral_mono hY2) ?_
  rw [lintegral_const_mul' _ _ hkν,
    lintegral_lintegral_swap (f := fun (d : MapData) (x : ℝ × ℝ) => ‖(d.ev x.1 x.2).2‖ₑ ^ 2)
      hm2.aemeasurable]
  refine ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hkν) ?_
  have hle : ∫⁻ x, ∫⁻ d, ‖(d.ev x.1 x.2).2‖ₑ ^ 2 ∂μ T ∂ν ≤ ∫⁻ _, B ∂ν :=
    lintegral_mono_ae (hae.mono fun x hx => hsq x hx)
  refine lt_of_le_of_lt hle ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hBtop) (measure_lt_top _ _)

/-! ### The martingale -/

/-- Sections of a square integrable function of two independent variables. -/
private lemma SumPiece_section {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) (Q : Measure β) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (H : α × β → ℝ) (hm : Measurable H) (hH : MemLp H 2 (P.prod Q)) :
    (∀ᵐ p ∂P, MemLp (fun r => H (p, r)) 2 Q) ∧ MemLp (fun p => ∫ r, H (p, r) ∂Q) 2 P := by
  have hsq : Integrable (fun x => H x ^ 2) (P.prod Q) := hH.integrable_sq
  have hsec : ∀ᵐ p ∂P, MemLp (fun r => H (p, r)) 2 Q := by
    filter_upwards [hsq.prod_right_ae] with p hp
    exact (memLp_two_iff_integrable_sq
      (hm.comp measurable_prodMk_left).aestronglyMeasurable).2 hp
  refine ⟨hsec, ?_⟩
  have hg : StronglyMeasurable fun p => ∫ r, H (p, r) ∂Q :=
    hm.stronglyMeasurable.integral_prod_right'
  refine (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2 ?_
  refine hsq.integral_prod_left.mono' (hg.measurable.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hsec] with p hp
  have h := variance_nonneg (fun r => H (p, r)) Q
  rw [variance_eq_sub hp] at h
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simp only [Pi.pow_apply] at h
  linarith

theorem SumPiece_holds : SumPiece := by
  intro hev hg μ hL _ δ _ _ T hT k hk
  have := hL.prob T hT
  have hY2 : MemLp (Yof δ) 2 (μ T) := SumPiece_memY hev hL hT
  have hmY := SumPiece_measY hev δ
  refine ⟨hY2, ?_⟩
  set N : ℕ := k ^ 4 with hN
  have hN0 : 0 < N := pow_pos hk 4
  set m : ℚ := stepLen T k with hm
  have hNq : (0 : ℚ) < (k : ℚ) ^ 4 := by
    have : (0 : ℚ) < k := by exact_mod_cast hk
    positivity
  have hm0 : 0 < m := by
    rw [hm]
    exact div_pos hT hNq
  have hNm : (N : ℚ) * m = T := by
    rw [hm, hN]
    unfold stepLen
    push_cast
    field_simp
  -- the conditional expectation given the first part of length `t`
  set g : ℚ → MapData → ℝ := fun t p =>
    ∫ r, Yof δ (SumPiece_J t (T - t) p r) ∂lawAt μ (T - t) with hgdef
  set S : ℚ → ℝ := fun t => ∫ p, g t p ^ 2 ∂lawAt μ t with hSdef
  have hmH : ∀ t : ℚ, Measurable fun x : MapData × MapData =>
      Yof δ (SumPiece_J t (T - t) x.1 x.2) := fun t => hmY.comp (SumPiece_measJ hg _ _)
  have hH : ∀ t : ℚ, 0 ≤ t → t ≤ T →
      MemLp (fun x : MapData × MapData => Yof δ (SumPiece_J t (T - t) x.1 x.2)) 2
        ((lawAt μ t).prod (lawAt μ (T - t))) := by
    intro t ht htT
    have hlaw := SumPiece_law hL ht (sub_nonneg.2 htT)
    rw [add_sub_cancel, SumPiece_lawAt_ne μ hT.ne'] at hlaw
    have h := hY2
    rw [hlaw] at h
    exact (memLp_map_measure_iff hmY.aestronglyMeasurable
      (SumPiece_measJ hg _ _).aemeasurable).1 h
  have hgm : ∀ t : ℚ, 0 ≤ t → t ≤ T → Measurable (g t) := by
    intro t ht htT
    have := SumPiece_prob hL (sub_nonneg.2 htT)
    exact ((hmH t).stronglyMeasurable.integral_prod_right'
      (ν := lawAt μ (T - t))).measurable
  have hg2 : ∀ t : ℚ, 0 ≤ t → t ≤ T → MemLp (g t) 2 (lawAt μ t) := by
    intro t ht htT
    have := SumPiece_prob hL ht
    have := SumPiece_prob hL (sub_nonneg.2 htT)
    exact (SumPiece_section _ _ _ (hmH t) (hH t ht htT)).2
  -- one step
  have hstep : ∀ j < N, stepCost μ δ T k j
      = ENNReal.ofReal (S (((j + 1 : ℕ) : ℚ) * m) - S ((j : ℚ) * m)) ∧
      0 ≤ S (((j + 1 : ℕ) : ℚ) * m) - S ((j : ℚ) * m) := by
    intro j hj
    set t : ℚ := (j : ℚ) * m with ht
    have htm : ((j + 1 : ℕ) : ℚ) * m = t + m := by
      rw [ht]
      push_cast
      ring
    rw [htm]
    have ht0 : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) hm0.le
    have htmT : t + m ≤ T := by
      rw [← htm, ← hNm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hm0.le
    set l : ℚ := T - (t + m) with hl
    have hl0 : 0 ≤ l := sub_nonneg.2 htmT
    have htm0 : t + m ≠ 0 := ne_of_gt (by linarith)
    have hTt : T - t = m + l := by
      rw [hl]
      ring
    have hpost : postLen T k j = l := by
      unfold postLen
      rw [← hm, ← hN, hl, ht, ← hNm, Nat.cast_sub (by omega : j ≤ N - 1),
        Nat.cast_sub (by omega : 1 ≤ N)]
      push_cast
      ring
    have hpre : preLen T k j = t := rfl
    have := SumPiece_prob hL ht0
    have := SumPiece_prob hL hm0.le
    have := SumPiece_prob hL hl0
    have := SumPiece_prob hL (add_nonneg ht0 hm0.le)
    have := SumPiece_prob hL (add_nonneg hm0.le hl0)
    have : IsProbabilityMeasure (lawAt μ (T - t)) :=
      SumPiece_prob hL (by rw [hTt]; exact add_nonneg hm0.le hl0)
    have hμm : μ (stepLen T k) = lawAt μ m := by
      rw [← hm, SumPiece_lawAt_ne μ hm0.ne']
    have hf : ∀ p b, fval μ δ t l p b = g (t + m) (SumPiece_J t m p b) := by
      intro p b
      have hjoin : ∀ r, join3 t l p b r
          = SumPiece_J (t + m) l (SumPiece_J t m p b) r := by
        intro r
        unfold join3 SumPiece_J
        by_cases h1 : t = 0
        · simp [h1, hm0.ne']
        · by_cases h2 : l = 0
          · simp [h1, h2, hm0.ne', htm0]
          · simp [h1, h2, hm0.ne', htm0]
      unfold fval
      simp only [hjoin, hgdef, ← hl]
    have hgm' := hgm (t + m) (add_nonneg ht0 hm0.le) htmT
    have hlaw := SumPiece_law hL ht0 hm0.le
    have hmJ := SumPiece_measJ hg t m
    -- `g (t + m)` as a function of the two parts
    have hG : MemLp (fun x : MapData × MapData => g (t + m) (SumPiece_J t m x.1 x.2)) 2
        ((lawAt μ t).prod (lawAt μ m)) := by
      have h := hg2 (t + m) (add_nonneg ht0 hm0.le) htmT
      rw [hlaw] at h
      exact (memLp_map_measure_iff hgm'.aestronglyMeasurable hmJ.aemeasurable).1 h
    have hsecG := (SumPiece_section _ _ (fun x => g (t + m) (SumPiece_J t m x.1 x.2))
      (hgm'.comp hmJ) hG).1
    -- averaging over the current interval gives back `g t`
    have hmean : ∀ᵐ p ∂lawAt μ t,
        ∫ b, g (t + m) (SumPiece_J t m p b) ∂lawAt μ m = g t p := by
      have h1 := (SumPiece_section _ _ _ (hmH t) (hH t ht0 (by linarith))).1
      have h2 := Measure.ae_ae_of_ae_prod (SumPiece_assoc hL ht0 hm0.le hl0)
      filter_upwards [h1, h2] with p hp hpa
      have hlaw2 := SumPiece_law hL hm0.le hl0
      have hmJ2 := SumPiece_measJ hg m l
      have hmF : Measurable fun r => Yof δ (SumPiece_J t (m + l) p r) := by
        have := (hmH t).comp (measurable_prodMk_left (x := p))
        rw [hTt] at this
        exact this
      rw [hTt] at hp
      have hint : Integrable (fun y : MapData × MapData =>
          Yof δ (SumPiece_J t (m + l) p (SumPiece_J m l y.1 y.2)))
          ((lawAt μ m).prod (lawAt μ l)) := by
        have h := (hp.integrable one_le_two)
        rw [hlaw2] at h
        exact (integrable_map_measure hmF.aestronglyMeasurable hmJ2.aemeasurable).1 h
      have hgt : g t p = ∫ r, Yof δ (SumPiece_J t (m + l) p r) ∂lawAt μ (m + l) := by
        simp only [hgdef, hTt]
      rw [hgt, hlaw2, integral_map hmJ2.aemeasurable hmF.aestronglyMeasurable,
        integral_prod _ hint]
      refine integral_congr_ae ?_
      filter_upwards [Measure.ae_ae_of_ae_prod hpa] with b hb
      simp only [hgdef, ← hl]
      refine integral_congr_ae ?_
      filter_upwards [hb] with r hr
      rw [hr]
    set D : MapData → ℝ := fun p =>
      (∫ b, g (t + m) (SumPiece_J t m p b) ^ 2 ∂lawAt μ m) - g t p ^ 2 with hD
    have hvar : ∀ᵐ p ∂lawAt μ t,
        evariance (fval μ δ t l p) (lawAt μ m) = ENNReal.ofReal (D p) ∧ 0 ≤ D p := by
      filter_upwards [hsecG, hmean] with p hp hpm
      have hfp : fval μ δ t l p = fun b => g (t + m) (SumPiece_J t m p b) := funext (hf p)
      have hv : variance (fun b => g (t + m) (SumPiece_J t m p b)) (lawAt μ m) = D p := by
        rw [variance_eq_sub hp, hpm]
        rfl
      rw [hfp, ← ofReal_variance hp, hv]
      exact ⟨rfl, hv ▸ variance_nonneg _ _⟩
    have hG2 : Integrable (fun x : MapData × MapData => g (t + m) (SumPiece_J t m x.1 x.2) ^ 2)
        ((lawAt μ t).prod (lawAt μ m)) := hG.integrable_sq
    have hgt2 : Integrable (fun p => g t p ^ 2) (lawAt μ t) :=
      (hg2 t ht0 (by linarith)).integrable_sq
    have hDint : Integrable D (lawAt μ t) := hG2.integral_prod_left.sub hgt2
    have hDS : ∫ p, D p ∂lawAt μ t = S (t + m) - S t := by
      have hA : ∫ p, ∫ b, g (t + m) (SumPiece_J t m p b) ^ 2 ∂lawAt μ m ∂lawAt μ t
          = S (t + m) := by
        rw [← integral_prod _ hG2]
        simp only [hSdef]
        rw [hlaw, integral_map (f := fun q => g (t + m) q ^ 2) hmJ.aemeasurable
          (hgm'.pow_const 2).aestronglyMeasurable]
      rw [hD, integral_sub (f := fun p => ∫ b, g (t + m) (SumPiece_J t m p b) ^ 2 ∂lawAt μ m)
        hG2.integral_prod_left hgt2, hA]
    have hD0 : 0 ≤ᵐ[lawAt μ t] D := hvar.mono fun p hp => hp.2
    refine ⟨?_, hDS ▸ integral_nonneg_of_ae hD0⟩
    unfold stepCost
    rw [hpre, hpost, hμm, ← hDS, ofReal_integral_eq_lintegral_ofReal hDint hD0]
    exact lintegral_congr_ae (hvar.mono fun p hp => hp.1)
  -- the two ends
  have hSN : S ((N : ℚ) * m) = ∫ d, Yof δ d ^ 2 ∂μ T := by
    have hgT : ∀ p, g T p = Yof δ p := by
      intro p
      have h0 : lawAt μ (T - T) = Measure.dirac 0 := by
        unfold lawAt
        rw [ite_eq_left (sub_self T)]
      simp only [hgdef, h0]
      simp [SumPiece_J, hT.ne']
    rw [hNm]
    simp only [hSdef, hgT, SumPiece_lawAt_ne μ hT.ne']
  have hS0 : S (((0 : ℕ) : ℚ) * m) = (∫ d, Yof δ d ∂μ T) ^ 2 := by
    have h0 : lawAt μ 0 = Measure.dirac 0 := by
      unfold lawAt
      rw [ite_eq_left rfl]
    have hg0 : g 0 0 = ∫ d, Yof δ d ∂μ T := by
      simp only [hgdef, sub_zero, SumPiece_lawAt_ne μ hT.ne']
      simp [SumPiece_J]
    have hm0' := hgm 0 le_rfl hT.le
    rw [Nat.cast_zero, zero_mul]
    simp only [hSdef, h0]
    rw [integral_dirac' _ _ (hm0'.pow_const 2).stronglyMeasurable, hg0]
  rw [Finset.sum_congr rfl fun j hj => (hstep j (Finset.mem_range.1 hj)).1,
    ← ENNReal.ofReal_sum_of_nonneg fun j hj => (hstep j (Finset.mem_range.1 hj)).2,
    Finset.sum_range_sub (fun j : ℕ => S ((j : ℚ) * m)), hSN, hS0, ← ofReal_variance hY2,
    variance_eq_sub hY2]
  rfl

end ArwHyper.Variance

#print axioms ArwHyper.Variance.SumPiece_holds
