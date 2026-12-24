/-
The scales: what is used about the kernel K_t, the elementary facts on the potential V(t)
(`Vsc`) and on its inverse `tau`, and the construction of these facts from
S03, S04, S06 and S07.
-/
import D4.Pieces.Walk
import D4.Pieces.Scales

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### Elementary facts on the kernel -/

theorem W04_edge_toE_sub (x y : Z4) : toE (x - y) = toE x - toE y := by
  unfold toE
  rw [← WithLp.toLp_sub]
  congr 1
  funext i
  simp [Pi.sub_apply]

theorem W04_edge_toE_zero : toE 0 = 0 := by
  have h := W04_edge_toE_sub 0 0
  simpa using h

theorem W04_edge_toE_apply (x : Z4) (i : Fin 4) : toE x i = (x i : ℝ) := rfl

theorem W04_edge_one_le {z : Z4} (hz : z ≠ 0) : 1 ≤ ‖toE z‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
  have h1 : (1 : ℝ) ≤ ‖toE z i‖ := by
    rw [W04_edge_toE_apply, Real.norm_eq_abs, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (by simpa using hi)
  exact h1.trans (PiLp.norm_apply_le (toE z) i)

theorem W04_edge_Klat_neg (χ : ℝ → ℝ) (t : ℝ) (z : Z4) :
    Klat χ t (-z) = Klat χ t z := by
  have h : toE (-z) = -toE z := by
    rw [← zero_sub, W04_edge_toE_sub, W04_edge_toE_zero, zero_sub]
  unfold Klat
  simp only [h, inner_neg_left, Real.cos_neg]

theorem W04_edge_Khat_nonneg {χ : ℝ → ℝ} (hχ : ∀ t, 0 ≤ χ t) (t : ℝ) (ξ : E4) :
    0 ≤ Khat χ t ξ := by
  have hm : ∀ j : ℕ, 0 ≤ moment χ j := fun j =>
    setIntegral_nonneg measurableSet_Ioi fun s hs =>
      mul_nonneg (pow_nonneg (le_of_lt hs) _) (hχ s)
  have h4 := hm 4
  have h2 := hm 2
  refine mul_nonneg (mul_nonneg (by positivity) (add_nonneg ?_ ?_))
    (tsum_nonneg fun j => hχ _)
  · exact div_nonneg (by positivity) h4
  · exact div_nonneg (by positivity) (by positivity)

theorem W04_edge_measurable_Khat {χ : ℝ → ℝ} (hc : Continuous χ) (hχ : ∀ t, 0 ≤ χ t) :
    Measurable fun p : ℝ × E4 => Khat χ p.1 p.2 := by
  have htheta : Measurable theta := by
    unfold theta lam
    refine Real.continuous_arccos.measurable.comp (Continuous.measurable ?_)
    refine (continuous_finsetSum _ fun i _ => ?_).div_const _
    exact Real.continuous_cos.comp (PiLp.continuous_apply 2 _ i)
  have hsum : Measurable fun p : ℝ × E4 =>
      ∑' j : ℤ, χ (p.1 * (theta p.2 + 2 * Real.pi * j)) := by
    have heq : (fun p : ℝ × E4 => ∑' j : ℤ, χ (p.1 * (theta p.2 + 2 * Real.pi * j))) =
        fun p => (∑' j : ℤ, ENNReal.ofReal (χ (p.1 * (theta p.2 + 2 * Real.pi * j)))).toReal := by
      funext p
      rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
      exact tsum_congr fun j => (ENNReal.toReal_ofReal (hχ _)).symm
    rw [heq]
    refine (Measurable.tsum fun j => ?_).ennreal_toReal
    refine (hc.measurable.comp ?_).ennreal_ofReal
    exact measurable_fst.mul ((htheta.comp measurable_snd).add_const _)
  unfold Khat
  refine Measurable.mul (Measurable.mul measurable_const ?_) hsum
  exact ((measurable_fst.pow_const 4).div_const _).add
    ((measurable_fst.pow_const 2).div_const _)

theorem W04_edge_measurable_Klat {χ : ℝ → ℝ} (hc : Continuous χ) (hχ : ∀ t, 0 ≤ χ t)
    (x : Z4) : Measurable fun t => Klat χ t x := by
  have h : StronglyMeasurable (Function.uncurry
      fun (t : ℝ) (ξ : E4) => Real.cos (inner ℝ (toE x) ξ) * Khat χ t ξ) := by
    refine Measurable.stronglyMeasurable (Measurable.mul ?_ (W04_edge_measurable_Khat hc hχ))
    exact (Real.continuous_cos.comp
      (continuous_const.inner continuous_snd)).measurable
  unfold Klat
  exact (h.integral_prod_right (ν := volume.restrict torusBox)).measurable.const_mul _

/-- What is used about the kernel. -/
structure W04_edge_Facts (χ : ℝ → ℝ) (B C6 c4 : ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ χ t
  C6_nonneg : 0 ≤ C6
  c4_pos : 0 < c4
  le_B : 1 ≤ B
  C6_le_B : 1 + C6 ≤ B
  meas : ∀ x : Z4, Measurable fun t => Klat χ t x
  pos : ∀ t, 0 < t → 0 < Klat χ t 0
  abs_le : ∀ t, 0 < t → ∀ x : Z4, |Klat χ t x| ≤ Klat χ t 0
  small : ∀ t, 0 < t → t ≤ 1 → Klat χ t 0 ≤ B * t
  lower : ∀ t, 1 ≤ t → c4 ≤ Klat χ t 0
  upper : ∀ t, 1 ≤ t → Klat χ t 0 ≤ 1 + C6 / t ^ 2
  lower1 : ∀ t, 1 ≤ t → 1 - C6 / t ^ 2 ≤ Klat χ t 0
  decay : ∀ t, 1 ≤ t → ∀ x : Z4, Klat χ t 0 - Klat χ t x ≤ C6 * (‖toE x‖ ^ 2 / t ^ 2)

noncomputable def W04_edge_f (χ : ℝ → ℝ) (x : Z4) (t : ℝ) : ℝ := Klat χ t x / t

namespace W04_edge_Facts

variable {χ : ℝ → ℝ} {B C6 c4 : ℝ}

theorem upper' (F : W04_edge_Facts χ B C6 c4) {t : ℝ} (ht : 1 ≤ t) :
    Klat χ t 0 ≤ 1 + C6 := by
  have h1 : (1 : ℝ) ≤ t ^ 2 := one_le_pow₀ ht
  exact (F.upper t ht).trans (add_le_add le_rfl (div_le_self F.C6_nonneg h1))

theorem f_le (F : W04_edge_Facts χ B C6 c4) (x : Z4) {t : ℝ} (ht : 0 < t) :
    |W04_edge_f χ x t| ≤ B := by
  have h0 : Klat χ t 0 ≤ B * t := by
    rcases le_total t 1 with h | h
    · exact F.small t ht h
    · calc Klat χ t 0 ≤ 1 + C6 := F.upper' h
        _ ≤ B := F.C6_le_B
        _ ≤ B * t := le_mul_of_one_le_right (by linarith [F.le_B]) h
  rw [W04_edge_f, abs_div, abs_of_pos ht, div_le_iff₀ ht]
  exact (F.abs_le t ht x).trans h0

theorem integrable (F : W04_edge_Facts χ B C6 c4) (x : Z4) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (W04_edge_f χ x) (Set.Ioc a b) := by
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    ((F.meas x).div measurable_id).aestronglyMeasurable B ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_)
  rw [Real.norm_eq_abs]
  exact F.f_le x (lt_of_le_of_lt ha ht.1)

theorem intervalIntegrable (F : W04_edge_Facts χ B C6 c4) (x : Z4) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable (W04_edge_f χ x) volume a b :=
  ⟨F.integrable x ha, F.integrable x hb⟩

theorem Vsc_eq (_F : W04_edge_Facts χ B C6 c4) {t : ℝ} (ht : 0 ≤ t) :
    Vsc χ t = ∫ q in (0 : ℝ)..t, W04_edge_f χ 0 q := by
  rw [intervalIntegral.integral_of_le ht]
  rfl

theorem Vsc_zero (F : W04_edge_Facts χ B C6 c4) : Vsc χ 0 = 0 := by
  rw [F.Vsc_eq le_rfl, intervalIntegral.integral_same]

theorem Vsc_sub (F : W04_edge_Facts χ B C6 c4) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Vsc χ b - Vsc χ a = ∫ q in a..b, W04_edge_f χ 0 q := by
  rw [F.Vsc_eq ha, F.Vsc_eq hb]
  exact intervalIntegral.integral_interval_sub_left (F.intervalIntegrable 0 le_rfl hb)
    (F.intervalIntegrable 0 le_rfl ha)

theorem f0_nonneg (F : W04_edge_Facts χ B C6 c4) {t : ℝ} (ht : 0 < t) :
    0 ≤ W04_edge_f χ 0 t := div_nonneg (F.pos t ht).le ht.le

theorem Vsc_mono (F : W04_edge_Facts χ B C6 c4) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Vsc χ a ≤ Vsc χ b := by
  have h := F.Vsc_sub ha (ha.trans hab)
  have h' : 0 ≤ ∫ q in a..b, W04_edge_f χ 0 q := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_nonneg measurableSet_Ioc fun t ht => F.f0_nonneg (lt_of_le_of_lt ha ht.1)
  linarith

theorem Vsc_cont (F : W04_edge_Facts χ B C6 c4) {N : ℝ} (_hN : 0 ≤ N) :
    ContinuousOn (Vsc χ) (Set.Icc 0 N) := by
  have h : ContinuousOn (fun t => ∫ q in Set.Ioc 0 t, W04_edge_f χ 0 q) (Set.Icc 0 N) :=
    intervalIntegral.continuousOn_primitive
      ((integrableOn_Icc_iff_integrableOn_Ioc enorm_ne_top).2 (F.integrable 0 le_rfl))
  exact h

theorem Vsc_one (F : W04_edge_Facts χ B C6 c4) : 0 ≤ Vsc χ 1 ∧ Vsc χ 1 ≤ B := by
  refine ⟨by simpa [F.Vsc_zero] using F.Vsc_mono le_rfl zero_le_one, ?_⟩
  rw [F.Vsc_eq zero_le_one]
  have h := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume)
    (f := W04_edge_f χ 0) (g := fun _ => B) zero_le_one
    (F.intervalIntegrable 0 le_rfl zero_le_one) intervalIntegrable_const
    (fun t ht => (le_abs_self _).trans (F.f_le 0 ht.1))
  simpa using h

/-- `V t - V 1` and `log t` differ by at most `C6/2`. -/
theorem Vsc_log (F : W04_edge_Facts χ B C6 c4) {t : ℝ} (ht : 1 ≤ t) :
    Real.log t - C6 / 2 ≤ Vsc χ t - Vsc χ 1 ∧ Vsc χ t - Vsc χ 1 ≤ Real.log t + C6 / 2 := by
  have ht0 : (0 : ℝ) < t := by linarith
  have hpos : ∀ q ∈ Set.uIcc (1 : ℝ) t, 0 < q := fun q hq => by
    rw [Set.uIcc_of_le ht] at hq
    linarith [hq.1]
  have hcont : ∀ s : ℝ, IntervalIntegrable (fun q : ℝ => q⁻¹ + s * (q ^ 3)⁻¹) volume 1 t := by
    intro s
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuousOn_inv₀.mono fun q hq => (hpos q hq).ne').add
      (continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_pow 3) fun q hq =>
        (pow_pos (hpos q hq) 3).ne'))
  have hval : ∀ s : ℝ, ∫ q in (1 : ℝ)..t, (q⁻¹ + s * (q ^ 3)⁻¹) =
      Real.log t + s / 2 * (1 - (t ^ 2)⁻¹) := by
    intro s
    have hd : ∀ q ∈ Set.uIcc (1 : ℝ) t,
        HasDerivAt (fun q => Real.log q - s / 2 * (q ^ 2)⁻¹) (q⁻¹ + s * (q ^ 3)⁻¹) q := by
      intro q hq
      have hq0 := hpos q hq
      have h1 := Real.hasDerivAt_log hq0.ne'
      have h2 := ((hasDerivAt_pow 2 q).inv (pow_pos hq0 2).ne').const_mul (s / 2)
      refine (h1.sub h2).congr_deriv ?_
      have : q ≠ 0 := hq0.ne'
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont s)]
    simp only [Real.log_one, one_pow, inv_one, mul_one]
    ring
  have hVs : Vsc χ t - Vsc χ 1 = ∫ q in (1 : ℝ)..t, W04_edge_f χ 0 q :=
    F.Vsc_sub zero_le_one ht0.le
  have hfi := F.intervalIntegrable 0 (a := 1) (b := t) zero_le_one ht0.le
  have hle : ∫ q in (1 : ℝ)..t, W04_edge_f χ 0 q ≤
      ∫ q in (1 : ℝ)..t, (q⁻¹ + C6 * (q ^ 3)⁻¹) := by
    refine intervalIntegral.integral_mono_on ht hfi (hcont C6) fun q hq => ?_
    have hq0 : (0 : ℝ) < q := by linarith [hq.1]
    have h := F.upper q hq.1
    have e : q⁻¹ + C6 * (q ^ 3)⁻¹ = (1 + C6 / q ^ 2) / q := by
      field_simp
    rw [e, W04_edge_f]
    exact div_le_div_of_nonneg_right h hq0.le
  have hge : ∫ q in (1 : ℝ)..t, (q⁻¹ + (-C6) * (q ^ 3)⁻¹) ≤
      ∫ q in (1 : ℝ)..t, W04_edge_f χ 0 q := by
    refine intervalIntegral.integral_mono_on ht (hcont (-C6)) hfi fun q hq => ?_
    have hq0 : (0 : ℝ) < q := by linarith [hq.1]
    have h := F.lower1 q hq.1
    have e : q⁻¹ + (-C6) * (q ^ 3)⁻¹ = (1 - C6 / q ^ 2) / q := by
      field_simp
      ring
    rw [e, W04_edge_f]
    exact div_le_div_of_nonneg_right h hq0.le
  rw [hval] at hle hge
  have h1 : 0 ≤ 1 - (t ^ 2)⁻¹ := by
    have := inv_le_one_of_one_le₀ (one_le_pow₀ (n := 2) ht)
    linarith
  have h2 : 1 - (t ^ 2)⁻¹ ≤ 1 := by
    have : 0 ≤ (t ^ 2)⁻¹ := by positivity
    linarith
  have h3 : C6 / 2 * (1 - (t ^ 2)⁻¹) ≤ C6 / 2 :=
    mul_le_of_le_one_right (by linarith [F.C6_nonneg]) h2
  have h4 : -C6 / 2 * (1 - (t ^ 2)⁻¹) = -(C6 / 2 * (1 - (t ^ 2)⁻¹)) := by ring
  constructor <;> linarith

theorem Vsc_le (F : W04_edge_Facts χ B C6 c4) {t : ℝ} (ht : 0 ≤ t) :
    Vsc χ t ≤ (B + C6 / 2) + Real.log (max 1 t) := by
  rcases le_total t 1 with h | h
  · rw [max_eq_left h, Real.log_one]
    have := F.Vsc_mono ht h
    linarith [F.Vsc_one.2, F.C6_nonneg]
  · rw [max_eq_right h]
    linarith [F.Vsc_one.2, (F.Vsc_log h).2]

theorem log_le_Vsc (F : W04_edge_Facts χ B C6 c4) {t : ℝ} (ht : 1 ≤ t) :
    Real.log t - (B + C6 / 2) ≤ Vsc χ t := by
  linarith [F.Vsc_one.1, (F.Vsc_log ht).1, F.le_B]

/-- `τ (V N) ≤ N`, and `V (τ m) = m` for `0 ≤ m ≤ V N`. -/
theorem tau_spec (F : W04_edge_Facts χ B C6 c4) {N m : ℝ} (hN : 0 ≤ N)
    (hm : 0 ≤ m) (hmn : m ≤ Vsc χ N) :
    0 ≤ tau χ m ∧ tau χ m ≤ N ∧ Vsc χ (tau χ m) = m := by
  have hivt := intermediate_value_Icc hN (F.Vsc_cont hN)
  rw [F.Vsc_zero] at hivt
  obtain ⟨t, ht, htm⟩ := hivt ⟨hm, hmn⟩
  have hbdd : BddBelow {t : ℝ | 0 ≤ t ∧ m ≤ Vsc χ t} := ⟨0, fun s hs => hs.1⟩
  have htmem : t ∈ {t : ℝ | 0 ≤ t ∧ m ≤ Vsc χ t} := ⟨ht.1, htm.ge⟩
  have hle : tau χ m ≤ t := csInf_le hbdd htmem
  have h0 : 0 ≤ tau χ m := le_csInf ⟨t, htmem⟩ fun s hs => hs.1
  refine ⟨h0, hle.trans ht.2, le_antisymm ((F.Vsc_mono h0 hle).trans_eq htm) ?_⟩
  have hclosed : IsClosed (Set.Icc 0 N ∩ Vsc χ ⁻¹' Set.Ici m) :=
    (F.Vsc_cont hN).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hmem : sInf (Set.Icc 0 N ∩ Vsc χ ⁻¹' Set.Ici m) ∈ Set.Icc 0 N ∩ Vsc χ ⁻¹' Set.Ici m :=
    hclosed.csInf_mem ⟨t, ht, htm.ge⟩ ⟨0, fun s hs => hs.1.1⟩
  have hge : tau χ m ≤ sInf (Set.Icc 0 N ∩ Vsc χ ⁻¹' Set.Ici m) :=
    csInf_le hbdd ⟨hmem.1.1, hmem.2⟩
  have hge' : sInf (Set.Icc 0 N ∩ Vsc χ ⁻¹' Set.Ici m) ≤ tau χ m := by
    refine le_csInf ⟨t, htmem⟩ fun s hs => ?_
    rcases le_total s N with h | h
    · exact csInf_le ⟨0, fun r hr => hr.1.1⟩ ⟨⟨hs.1, h⟩, hs.2⟩
    · exact hmem.1.2.trans h
  have e : tau χ m = sInf (Set.Icc 0 N ∩ Vsc χ ⁻¹' Set.Ici m) := le_antisymm hge hge'
  rw [e]
  exact hmem.2

theorem tau_mono (_F : W04_edge_Facts χ B C6 c4) {N m m' : ℝ} (hN : 0 ≤ N)
    (_hm : 0 ≤ m) (hmm : m ≤ m') (hmn : m' ≤ Vsc χ N) : tau χ m ≤ tau χ m' := by
  refine csInf_le_csInf ⟨0, fun s hs => hs.1⟩ ?_ fun s hs => ⟨hs.1, hmm.trans hs.2⟩
  exact ⟨N, hN, hmn⟩

/-- `1 ≤ e^{D} e^{-V b} max(1,b)` in the form used below. -/
theorem inv_max_le (F : W04_edge_Facts χ B C6 c4) {b : ℝ} (hb : 0 ≤ b) :
    (max 1 b)⁻¹ ≤ Real.exp (B + C6 / 2) * Real.exp (-Vsc χ b) := by
  have h0 : (0 : ℝ) < max 1 b := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [← Real.exp_add, ← Real.exp_log h0, ← Real.exp_neg]
  apply Real.exp_le_exp.2
  linarith [F.Vsc_le hb]

end W04_edge_Facts

/-- The kernel facts, from the statements on the scales. -/
theorem W04_edge_facts (h3 : S03_origin) (h6 : S06_scalebounds) (h4 : S04_lower)
    (h7 : S07_kappa) (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) :
    ∃ B C6 c4 : ℝ, W04_edge_Facts χ B C6 c4 := by
  obtain ⟨hpos, C3, hC3⟩ := h3 χ hχ
  obtain ⟨C6', hC6'⟩ := h6 χ hχ
  obtain ⟨c4, hc4, hlow⟩ := h4 χ hχ
  obtain ⟨_, hκ0, _⟩ := h7 χ hχ
  set C6 : ℝ := max C6' 0 with hC6def
  have hC60 : 0 ≤ C6 := le_max_right _ _
  set B : ℝ := max (max C3 1) (1 + C6) with hBdef
  have hB1 : 1 ≤ B := (le_max_right C3 1).trans (le_max_left _ _)
  have hC3B : C3 ≤ B := (le_max_left C3 1).trans (le_max_left _ _)
  have habs : ∀ t : ℝ, 1 ≤ t → |Klat χ t 0 - 1| ≤ C6 / t ^ 2 := by
    intro t ht
    have h := (hC6' t ht).1 0
    rw [W04_edge_toE_zero, smul_zero, hκ0] at h
    exact h.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  exact ⟨B, C6, c4,
    { nonneg := hχ.nonneg
      C6_nonneg := hC60
      c4_pos := hc4
      le_B := hB1
      C6_le_B := le_max_right _ _
      meas := fun x => W04_edge_measurable_Klat χ.continuous hχ.nonneg x
      pos := fun t ht => (hpos t ht).1
      abs_le := fun t ht x => (hpos t ht).2 x
      small := fun t ht h1 => (hC3 t ⟨ht, h1⟩).trans (mul_le_mul_of_nonneg_right hC3B ht.le)
      lower := hlow
      upper := fun t ht => by
        have := (le_abs_self _).trans (habs t ht)
        linarith
      lower1 := fun t ht => by
        have := (neg_abs_le _).trans' (neg_le_neg (habs t ht))
        linarith
      decay := fun t ht x => (((hC6' t ht).2 x).2).trans
        (mul_le_mul (le_max_left _ _) (min_le_right _ _) (le_min zero_le_one (by positivity))
          hC60) }⟩

end D4
