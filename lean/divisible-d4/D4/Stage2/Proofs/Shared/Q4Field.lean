/- The lattice field `h_n + F_N` recentred at a site: its covariance, and equality in law of
centred Gaussian families with one covariance. -/
import D4.Proofs.Shared.ScaleFacts
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Process.FiniteDimensionalLaws

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-! ### Centred Gaussian families with one covariance -/

private lemma Q4_side {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype I] (X : I → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (hX2 : ∀ i, MemLp (X i) 2 P)
    (hX0 : ∀ i, ∫ ω, X i ω ∂P = 0) (L : StrongDual ℝ (I → ℝ)) (c : I → ℝ)
    (hL : ∀ v : I → ℝ, L v = ∑ i, c i * v i) :
    ∫ z, L z ∂(P.map fun ω i => X i ω) = 0 ∧
      variance L (P.map fun ω i => X i ω)
        = ∑ i, ∑ j, c i * c j * ∫ ω, X i ω * X j ω ∂P := by
  have hm : AEMeasurable (fun ω i => X i ω) P := (Measurable.of_eval hXm).aemeasurable
  have h0 : ∫ ω, L (fun i => X i ω) ∂P = 0 := by
    simp only [hL]
    rw [integral_finsetSum _ fun i _ => ((hX2 i).integrable one_le_two).const_mul _]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, hX0, mul_zero]
  refine ⟨?_, ?_⟩
  · rw [integral_map hm L.continuous.aestronglyMeasurable]
    exact h0
  · rw [variance_map L.continuous.aemeasurable hm]
    change variance (fun ω => L fun i => X i ω) P = _
    rw [variance_of_integral_eq_zero (L.continuous.comp_aestronglyMeasurable
        hm.aestronglyMeasurable).aemeasurable (by exact h0)]
    have hsq : ∀ ω, (L fun i => X i ω) ^ 2
        = ∑ i, ∑ j, c i * c j * (X i ω * X j ω) := by
      intro ω
      simp only [hL, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hint : ∀ i j : I, Integrable (fun ω => c i * c j * (X i ω * X j ω)) P := fun i j =>
      ((hX2 i).integrable_mul (hX2 j)).const_mul _
    simp only [hsq]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint i j]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

/-- Two centred Gaussian families with the same second moments have one law. -/
theorem Q4_identDistrib {T Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : T → Ω → ℝ) (Y : T → Ω' → ℝ) (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y Q)
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (hX0 : ∀ t, ∫ ω, X t ω ∂P = 0) (hY0 : ∀ t, ∫ ω, Y t ω ∂Q = 0)
    (hc : ∀ s t, ∫ ω, X s ω * X t ω ∂P = ∫ ω, Y s ω * Y t ω ∂Q) :
    IdentDistrib (fun ω t => X t ω) (fun ω t => Y t ω) P Q := by
  classical
  have hmX : Measurable fun ω t => X t ω := Measurable.of_eval hXm
  have hmY : Measurable fun ω t => Y t ω := Measurable.of_eval hYm
  refine ⟨hmX.aemeasurable, hmY.aemeasurable, ?_⟩
  have hfin : ∀ I : Finset T,
      P.map (fun ω (i : I) => X i ω) = Q.map (fun ω (i : I) => Y i ω) := by
    intro I
    have : IsGaussian (P.map fun ω (i : I) => X i ω) := (hX.hasGaussianLaw I).isGaussian_map
    have : IsGaussian (Q.map fun ω (i : I) => Y i ω) := (hY.hasGaussianLaw I).isGaussian_map
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    set c : I → ℝ := fun i => L (Pi.single i 1) with hcdef
    have hL : ∀ v : I → ℝ, L v = ∑ i, c i * v i := by
      intro v
      conv_lhs => rw [← Finset.univ_sum_single v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (Pi.single i (v i) : I → ℝ) = v i • Pi.single i 1 := by
        rw [← Pi.single_smul', smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul, mul_comm]
    have h1 := Q4_side (P := P) (fun i : I => X i) (fun i => hXm _)
      (fun i => (hX.hasGaussianLaw_eval _).memLp_two) (fun i => hX0 _) L c hL
    have h2 := Q4_side (P := Q) (fun i : I => Y i) (fun i => hYm _)
      (fun i => (hY.hasGaussianLaw_eval _).memLp_two) (fun i => hY0 _) L c hL
    rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
      IsGaussian.map_eq_gaussianReal L, IsGaussian.map_eq_gaussianReal L, h1.1, h2.1, h1.2, h2.2]
    simp only [hc]
  have h1 := isProjectiveLimit_map (P := P) (X := X) hmX.aemeasurable
  have h2 := isProjectiveLimit_map (P := Q) (X := Y) hmY.aemeasurable
  have h3 : (fun I : Finset T => P.map (fun ω => I.restrict (X · ω))) =
      fun I : Finset T => Q.map (fun ω => I.restrict (Y · ω)) := funext hfin
  rw [h3] at h1
  exact h1.unique h2

/-! ### The kernel terms -/

/-- `K_t(x-y) - K_t(x) - K_t(y) + K_t(0)`. -/
noncomputable def Q4_g (χ : ℝ → ℝ) (t : ℝ) (x y : Z4) : ℝ :=
  Klat χ t (x - y) - Klat χ t x - Klat χ t y + Klat χ t 0

theorem Q4_covF (χ : ℝ → ℝ) (N : ℝ) (x y : Z4) :
    covF χ N x y = ∫ t in Set.Ioi N, Q4_g χ t x y / t := rfl

theorem Q4_norm_toE_sub (x y : Z4) : ‖toE x - toE y‖ = ‖toE (x - y)‖ := by
  rw [W04_edge_toE_sub]

theorem Q4_integrable_cube {N : ℝ} (hN : 0 < N) (M : ℝ) :
    IntegrableOn (fun t : ℝ => M / t ^ 3) (Set.Ioi N) ∧
      ∫ t in Set.Ioi N, M / t ^ 3 = M / (2 * N ^ 2) := by
  have h : Set.EqOn (fun t : ℝ => M / t ^ 3) (fun t => M * t ^ (-3 : ℝ)) (Set.Ioi N) := by
    intro t ht
    have ht0 : 0 < t := hN.trans ht
    simp only
    rw [Real.rpow_neg ht0.le, div_eq_mul_inv]
    norm_num
  refine ⟨?_, ?_⟩
  · exact IntegrableOn.congr_fun
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hN).const_mul M) h.symm
      measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi h, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hN]
    rw [show (-3 : ℝ) + 1 = -2 by norm_num, Real.rpow_neg hN.le, Real.rpow_two]
    field_simp

theorem Q4_integrable_far {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ) {C : ℝ}
    (hC : ∀ t : ℝ, 1 ≤ t → ∀ x : Z4, 0 ≤ Klat χ t 0 - Klat χ t x ∧
      Klat χ t 0 - Klat χ t x ≤ C * min 1 (‖toE x‖ ^ 2 / t ^ 2))
    (hC0 : 0 ≤ C) {N : ℝ} (hN : 1 ≤ N) (x y : Z4) :
    IntegrableOn (fun t => Q4_g χ t x y / t) (Set.Ioi N) := by
  have hN0 : 0 < N := by linarith
  have hm := W04_edge_measurable_Klat (χ := χ) χ.continuous hχ.nonneg
  refine Integrable.mono' (Q4_integrable_cube hN0
    (C * (‖toE x‖ ^ 2 + ‖toE y‖ ^ 2 + ‖toE (x - y)‖ ^ 2))).1
    ((((((hm _).sub (hm _)).sub (hm _)).add (hm _)).div measurable_id).aestronglyMeasurable) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : N < t) => ?_
  have ht1 : 1 ≤ t := hN.trans ht.le
  have ht0 : 0 < t := by linarith
  have key : ∀ v : Z4, 0 ≤ Klat χ t 0 - Klat χ t v ∧
      Klat χ t 0 - Klat χ t v ≤ C * ‖toE v‖ ^ 2 / t ^ 2 := by
    intro v
    refine ⟨(hC t ht1 v).1, (hC t ht1 v).2.trans ?_⟩
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hC0
  have hg : |Q4_g χ t x y| ≤
      C * (‖toE x‖ ^ 2 + ‖toE y‖ ^ 2 + ‖toE (x - y)‖ ^ 2) / t ^ 2 := by
    rw [mul_add, mul_add, add_div, add_div, abs_le]
    unfold Q4_g
    have a := key x
    have b := key y
    have c := key (x - y)
    constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0, pow_succ t 2, ← div_div]
  exact div_le_div_of_nonneg_right hg ht0.le

theorem Q4_integrable_near (h3 : S03_origin) (h8 : S08_variance) {χ : 𝓢(ℝ, ℝ)}
    (hχ : Admissible χ) {N : ℝ} (hN : 0 < N) (v : Z4) :
    IntegrableOn (fun t => Klat χ t v / t) (Set.Ioc 0 N) := by
  obtain ⟨_, _, _, _, hVint, _, _⟩ := h8 χ hχ
  have hm := W04_edge_measurable_Klat (χ := χ) χ.continuous hχ.nonneg
  refine Integrable.mono' (hVint N hN) ((hm v).div measurable_id).aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ht.1]
  exact div_le_div_of_nonneg_right (((h3 χ hχ).1 t ht.1).2 v) ht.1.le

/-! ### The recentred field -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {χ : ℝ → ℝ} {N : ℝ} {h : ℝ → Z4 → Ω → ℝ} {Fl : Z4 → Ω → ℝ}

/-- `h_n(x + z) + F(x + z) - F(x)`. -/
noncomputable def Q4_field (χ : ℝ → ℝ) (N : ℝ) (h : ℝ → Z4 → Ω → ℝ) (Fl : Z4 → Ω → ℝ)
    (x z : Z4) (ω : Ω) : ℝ :=
  h (Vsc χ N) (x + z) ω + Fl (x + z) ω - Fl x ω

omit [IsProbabilityMeasure P] in
theorem Q4_field_measurable (hin : IsLatticeInput χ N P h Fl) (x z : Z4) :
    Measurable (Q4_field χ N h Fl x z) :=
  ((hin.measurable_h _ _).add (hin.measurable_F _)).sub (hin.measurable_F _)

omit [IsProbabilityMeasure P] in
theorem Q4_field_gaussian (hin : IsLatticeInput χ N P h Fl) (x : Z4) :
    IsGaussianProcess (Q4_field χ N h Fl x) P := by
  classical
  refine hin.gaussian.of_isGaussianProcess fun z => ?_
  set a : (ℝ × Z4) ⊕ Z4 := Sum.inl (Vsc χ N, x + z) with ha
  set b : (ℝ × Z4) ⊕ Z4 := Sum.inr (x + z) with hb
  set c : (ℝ × Z4) ⊕ Z4 := Sum.inr x with hc
  set I : Finset ((ℝ × Z4) ⊕ Z4) := {a, b, c} with hI
  have ma : a ∈ I := by simp [hI]
  have mb : b ∈ I := by simp [hI]
  have mc : c ∈ I := by simp [hI]
  refine ⟨I, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) ⟨a, ma⟩
    + ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) ⟨b, mb⟩
    - ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) ⟨c, mc⟩, fun ω => ?_⟩
  rfl

omit [IsProbabilityMeasure P] in
private lemma Q4_memh (hin : IsLatticeInput χ N P h Fl) (s : ℝ) (x : Z4) : MemLp (h s x) 2 P :=
  (hin.gaussian.hasGaussianLaw_eval (Sum.inl (s, x))).memLp_two

omit [IsProbabilityMeasure P] in
/-- The pinned field lies in `L²`. -/
theorem Q4_memF (hin : IsLatticeInput χ N P h Fl) (x : Z4) : MemLp (Fl x) 2 P :=
  (hin.gaussian.hasGaussianLaw_eval (Sum.inr x)).memLp_two

theorem Q4_field_mean (hin : IsLatticeInput χ N P h Fl) (x z : Z4) :
    ∫ ω, Q4_field χ N h Fl x z ω ∂P = 0 := by
  have i1 : Integrable (h (Vsc χ N) (x + z)) P := (Q4_memh hin _ _).integrable one_le_two
  have i2 : Integrable (Fl (x + z)) P := (Q4_memF hin _).integrable one_le_two
  have i3 : Integrable (Fl x) P := (Q4_memF hin _).integrable one_le_two
  have i12 : Integrable (fun ω => h (Vsc χ N) (x + z) ω + Fl (x + z) ω) P := i1.add i2
  unfold Q4_field
  rw [integral_sub i12 i3, integral_add i1 i2, hin.centred_h, hin.centred_F, hin.centred_F,
    add_zero, sub_zero]

omit [IsProbabilityMeasure P] in
/-- The second moments of the recentred field do not depend on the centre. -/
theorem Q4_field_cov (_h3 : S03_origin) (h6 : S06_scalebounds) (h8 : S08_variance)
    {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ) (hN : 1 ≤ N) (hin : IsLatticeInput χ N P h Fl)
    (x z z' : Z4) :
    ∫ ω, Q4_field χ N h Fl x z ω * Q4_field χ N h Fl x z' ω ∂P
      = covH χ N (Vsc χ N) (Vsc χ N) z z' + covF χ N z z' := by
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨_, hmono, hV0, _, _, _, _⟩ := h8 χ hχ
  have hn0 : 0 ≤ Vsc χ N := by
    have := hmono.monotoneOn (Set.self_mem_Ici) (Set.mem_Ici.mpr hN0.le) hN0.le
    rwa [hV0] at this
  obtain ⟨C0, hC0⟩ := h6 χ hχ
  have hfar : ∀ t : ℝ, 1 ≤ t → ∀ v : Z4, 0 ≤ Klat χ t 0 - Klat χ t v ∧
      Klat χ t 0 - Klat χ t v ≤ max C0 0 * min 1 (‖toE v‖ ^ 2 / t ^ 2) := fun t ht v =>
    ⟨((hC0 t ht).2 v).1, ((hC0 t ht).2 v).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (le_min zero_le_one (by positivity)))⟩
  set n := Vsc χ N with hn
  set a := h n (x + z) with ha
  set a' := h n (x + z') with ha'
  set b := Fl (x + z) with hb
  set b' := Fl (x + z') with hb'
  set c := Fl x with hc
  have ma : MemLp a 2 P := Q4_memh hin _ _
  have ma' : MemLp a' 2 P := Q4_memh hin _ _
  have mb : MemLp b 2 P := Q4_memF hin _
  have mb' : MemLp b' 2 P := Q4_memF hin _
  have mc : MemLp c 2 P := Q4_memF hin _
  have hn' : n ∈ Set.Icc 0 (Vsc χ N) := ⟨hn0, le_rfl⟩
  have eaa : ∫ ω, a ω * a' ω ∂P = covH χ N n n z z' := by
    rw [ha, ha', hin.cov_h n hn' n hn']
    unfold covH
    simp only [add_sub_add_left_eq_sub]
  have eab : ∫ ω, a ω * (b' ω - c ω) ∂P = 0 := by
    have i1 : Integrable (fun ω => a ω * b' ω) P := ma.integrable_mul mb'
    have i2 : Integrable (fun ω => a ω * c ω) P := ma.integrable_mul mc
    simp only [mul_sub]
    rw [integral_sub i1 i2, ha, hb', hc, hin.cov_hF, hin.cov_hF, sub_zero]
  have eba : ∫ ω, (b ω - c ω) * a' ω ∂P = 0 := by
    have i1 : Integrable (fun ω => a' ω * b ω) P := ma'.integrable_mul mb
    have i2 : Integrable (fun ω => a' ω * c ω) P := ma'.integrable_mul mc
    have e : ∀ ω, (b ω - c ω) * a' ω = a' ω * b ω - a' ω * c ω := fun ω => by ring
    simp only [e]
    rw [integral_sub i1 i2, ha', hb, hc, hin.cov_hF, hin.cov_hF, sub_zero]
  have ebb : ∫ ω, (b ω - c ω) * (b' ω - c ω) ∂P = covF χ N z z' := by
    have i1 : Integrable (fun ω => b ω * b' ω) P := mb.integrable_mul mb'
    have i2 : Integrable (fun ω => b ω * c ω) P := mb.integrable_mul mc
    have i3 : Integrable (fun ω => c ω * b' ω) P := mc.integrable_mul mb'
    have i4 : Integrable (fun ω => c ω * c ω) P := mc.integrable_mul mc
    have e : ∀ ω, (b ω - c ω) * (b' ω - c ω)
        = (b ω * b' ω - b ω * c ω) - (c ω * b' ω - c ω * c ω) := fun ω => by ring
    have i12 : Integrable (fun ω => b ω * b' ω - b ω * c ω) P := i1.sub i2
    have i34 : Integrable (fun ω => c ω * b' ω - c ω * c ω) P := i3.sub i4
    simp only [e]
    rw [integral_sub i12 i34, integral_sub i1 i2, integral_sub i3 i4, hb, hb', hc, hin.cov_F,
      hin.cov_F, hin.cov_F, hin.cov_F]
    simp only [Q4_covF]
    have j : ∀ u v : Z4, IntegrableOn (fun t => Q4_g χ t u v / t) (Set.Ioi N) := fun u v =>
      Q4_integrable_far hχ hfar (le_max_right _ _) hN u v
    have j12 : IntegrableOn (fun t => Q4_g χ t (x + z) (x + z') / t
        - Q4_g χ t (x + z) x / t) (Set.Ioi N) := (j _ _).sub (j _ _)
    have j34 : IntegrableOn (fun t => Q4_g χ t x (x + z') / t
        - Q4_g χ t x x / t) (Set.Ioi N) := (j _ _).sub (j _ _)
    rw [← integral_sub (j _ _) (j _ _), ← integral_sub (j _ _) (j _ _), ← integral_sub j12 j34]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have s1 : x + z - (x + z') = z - z' := add_sub_add_left_eq_sub _ _ _
    have s2 : x + z - x = z := add_sub_cancel_left _ _
    have s3 : x - (x + z') = -z' := by abel
    have s4 : x - x = (0 : Z4) := sub_self _
    simp only [Q4_g, s1, s2, s3, s4, W04_edge_Klat_neg]
    ring
  have i1 : Integrable (fun ω => a ω * a' ω) P := ma.integrable_mul ma'
  have i2 : Integrable (fun ω => a ω * (b' ω - c ω)) P := ma.integrable_mul (mb'.sub mc)
  have i3 : Integrable (fun ω => (b ω - c ω) * a' ω) P := (mb.sub mc).integrable_mul ma'
  have i4 : Integrable (fun ω => (b ω - c ω) * (b' ω - c ω)) P :=
    (mb.sub mc).integrable_mul (mb'.sub mc)
  have e : ∀ ω, Q4_field χ N h Fl x z ω * Q4_field χ N h Fl x z' ω
      = (a ω * a' ω + a ω * (b' ω - c ω))
        + ((b ω - c ω) * a' ω + (b ω - c ω) * (b' ω - c ω)) := fun ω => by
    simp only [Q4_field, ← hn, ← ha, ← ha', ← hb, ← hb', ← hc]
    ring
  have i12 : Integrable (fun ω => a ω * a' ω + a ω * (b' ω - c ω)) P := i1.add i2
  have i34 : Integrable (fun ω => (b ω - c ω) * a' ω + (b ω - c ω) * (b' ω - c ω)) P := i3.add i4
  simp only [e]
  rw [integral_add i12 i34, integral_add i1 i2, integral_add i3 i4, eaa, eab, eba, ebb,
    add_zero, zero_add]

end D4
