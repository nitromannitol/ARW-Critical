-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
C11 (l.978-980): the variance of the difference of two neighbouring paths up to `n - L`.
Also the facts on `K_t(x)/t` near zero that C14 uses.
-/
import D4.Pieces.Charge
import D4.Proofs.Shared.KernelBasic

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

lemma C11_replacedVariance_meas (χ : 𝓢(ℝ, ℝ)) (x : Z4) :
    Measurable fun t : ℝ => Klat χ t x := by
  have h : Measurable fun p : ℝ × E4 => Real.cos (inner ℝ (toE x) p.2) * Khat χ p.1 p.2 := by
    have hθ : Measurable fun p : ℝ × E4 => theta p.2 := by
      unfold theta lam
      exact Real.continuous_arccos.measurable.comp
        (Continuous.measurable (by fun_prop))
    have hsum : Measurable fun p : ℝ × E4 => ∑' j : ℤ, χ (p.1 * (theta p.2 + 2 * Real.pi * j)) :=
      Measurable.tsum fun j => χ.continuous.measurable.comp
        (measurable_fst.mul (hθ.add_const _))
    have hc : Measurable fun p : ℝ × E4 => Real.cos (inner ℝ (toE x) p.2) :=
      Continuous.measurable (by fun_prop)
    unfold Khat
    exact hc.mul (((measurable_const.mul (((measurable_fst.pow_const 4).div_const _).add
      ((measurable_fst.pow_const 2).div_const _)))).mul hsum)
  unfold Klat
  exact (h.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict torusBox)).measurable.const_mul _

lemma C11_replacedVariance_abs (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) (t : ℝ) (ht : 0 < t) (x : Z4) :
    |Klat χ t x| ≤ Klat χ t 0 := by
  have h0 : toE (0 : Z4) = 0 := by
    ext i
    simp [toE]
  unfold Klat
  rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ ((2 * Real.pi) ^ 4)⁻¹ by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [h0, inner_zero_left, Real.cos_zero, one_mul]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    ((kb_Khat_continuous χ hχ t ht).continuousOn.integrableOn_compact kb_torus_compact)
    (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kb_Khat_nonneg χ hχ t ht ξ)]
  exact mul_le_of_le_one_left (kb_Khat_nonneg χ hχ t ht ξ) (Real.abs_cos_le_one _)

lemma C11_replacedVariance_integrable (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) (h8 : S08_variance)
    (z : Z4) (a b : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (fun q => Klat χ q z / q) (Set.Ioc a b) := by
  obtain ⟨_, _, _, _, hint, _⟩ := h8 χ hχ
  rcases le_or_gt b 0 with hb | hb
  · rw [Set.Ioc_eq_empty (by linarith : ¬ a < b)]
    exact integrableOn_empty
  refine Integrable.mono' ((hint b hb).mono_set (Set.Ioc_subset_Ioc_left ha))
    (((C11_replacedVariance_meas χ z).div measurable_id).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun q hq => ?_)
  have hq0 : 0 < q := lt_of_le_of_lt ha hq.1
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hq0]
  exact div_le_div_of_nonneg_right (C11_replacedVariance_abs χ hχ q hq0 z) hq0.le

private theorem C11_replacedVariance_cube {a N : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => (t ^ 3)⁻¹) (Set.Ioc a N) ∧
      ∫ t in Set.Ioc a N, (t ^ 3)⁻¹ ≤ (a ^ 2)⁻¹ / 2 := by
  have e : Set.EqOn (fun t : ℝ => t ^ (-3 : ℝ)) (fun t => (t ^ 3)⁻¹) (Set.Ioi a) := by
    intro t ht
    have ht0 : 0 < t := ha.trans ht
    dsimp only
    rw [Real.rpow_neg ht0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hi : IntegrableOn (fun t : ℝ => (t ^ 3)⁻¹) (Set.Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) ha).congr_fun e measurableSet_Ioi
  have hv : ∫ t in Set.Ioi a, (t ^ 3)⁻¹ = (a ^ 2)⁻¹ / 2 := by
    rw [← setIntegral_congr_fun measurableSet_Ioi e, integral_Ioi_rpow_of_lt (by norm_num) ha]
    rw [show (-3 : ℝ) + 1 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha.le, Real.rpow_natCast]
    push_cast
    ring
  refine ⟨hi.mono_set Set.Ioc_subset_Ioi_self, (setIntegral_mono_set hi ?_
    (Eventually.of_forall Set.Ioc_subset_Ioi_self)).trans_eq hv⟩
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  have ht0 : 0 < t := ha.trans ht
  positivity

theorem C11_replacedVariance_holds (h6 : S06_scalebounds) (h8 : S08_variance) :
    C11_replacedVariance := by
  intro χ hχ M hM
  obtain ⟨C6, hC6⟩ := h6 χ hχ
  obtain ⟨_, hmono, hV0, _, _, htau, C8, hC8⟩ := h8 χ hχ
  set K : ℝ := cstar χ + max C8 0 with hK
  refine ⟨4 * (M : ℝ) ^ 2 * max C6 0 * Real.exp (2 * K), Vsc χ 1, fun L hL => ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
  intro Ω _ P _ h Fl hI x y hy s hs
  have hV1 : 0 < Vsc χ 1 := by
    have := hmono (Set.self_mem_Ici) (Set.mem_Ici.2 zero_le_one) zero_lt_one
    rwa [hV0] at this
  have hL0 : 0 ≤ L := hV1.le.trans hL
  have hsV : s ∈ Set.Icc 0 (Vsc χ N) := ⟨hs.1, hs.2.trans (by linarith)⟩
  have hm : L ≤ Vsc χ N - s := by linarith [hs.2]
  have hmV : Vsc χ N - s ≤ Vsc χ N := by linarith [hs.1]
  set a : ℝ := tau χ (Vsc χ N - s) with ha
  have haN : a ≤ N :=
    csInf_le ⟨0, fun t ht => ht.1⟩ ⟨zero_le_one.trans hN, hmV⟩
  have hTa : tau χ L ≤ a :=
    csInf_le_csInf ⟨0, fun t ht => ht.1⟩ ⟨N, zero_le_one.trans hN, hmV⟩
      fun t ht => ⟨ht.1, hm.trans ht.2⟩
  obtain ⟨hT0, hVT⟩ := htau L hL0
  have hT1 : 1 ≤ tau χ L := by
    by_contra hc
    push Not at hc
    have := hmono (Set.mem_Ici.2 hT0) (Set.mem_Ici.2 zero_le_one) hc
    rw [hVT] at this
    linarith
  have hexp : Real.exp (L - K) ≤ tau χ L := by
    have h1 := (abs_le.1 (hC8 (tau χ L) hT1)).2
    rw [hVT] at h1
    have h2 : C8 / tau χ L ^ 2 ≤ max C8 0 :=
      (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans
        (div_le_self (le_max_right _ _) (one_le_pow₀ hT1))
    have h3 : L - K ≤ Real.log (tau χ L) := by rw [hK]; linarith
    calc Real.exp (L - K) ≤ Real.exp (Real.log (tau χ L)) := Real.exp_le_exp.2 h3
      _ = tau χ L := Real.exp_log (by linarith)
  have ha1 : 1 ≤ a := hT1.trans hTa
  have ha0 : 0 < a := by linarith
  -- the increment `y - x`
  have hz : ‖toE (y - x)‖ ≤ 2 * (M : ℝ) := by
    have hM0 : (M : ℤ) ≠ 0 := by omega
    have hcoord : ∀ i, |((y - x) i : ℝ)| ≤ (M : ℝ) := by
      intro i
      have h1 := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hy i)
      dsimp only at h1
      have h2 := Int.emod_nonneg (x i) hM0
      have h3 := Int.emod_lt_of_pos (x i) (show (0 : ℤ) < M by omega)
      have h4 := Int.mul_ediv_add_emod (x i) (M : ℤ)
      have h5 : |(y - x) i| ≤ (M : ℤ) := by
        rw [Pi.sub_apply, abs_le]
        constructor <;> omega
      exact_mod_cast h5
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
    have h1 : ∀ i : Fin 4, ‖(toE (y - x)) i‖ ^ 2 ≤ (M : ℝ) ^ 2 := by
      intro i
      have : ‖(toE (y - x)) i‖ ≤ (M : ℝ) := by
        have := hcoord i
        simpa [toE] using this
      exact pow_le_pow_left₀ (norm_nonneg _) this 2
    refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  -- the variance as one integral
  have hmem : ∀ v : Z4, MemLp (h s v) 2 P := fun v =>
    (hI.gaussian.hasGaussianLaw_eval (Sum.inl (s, v))).memLp_two
  have hprod : ∀ u v : Z4, Integrable (fun ω => h s u ω * h s v ω) P := fun u v =>
    (hmem u).integrable_mul (hmem v)
  have hcov : ∀ u v : Z4, ∫ ω, h s u ω * h s v ω ∂P = ∫ t in Set.Ioc a N, Klat χ t (u - v) / t := by
    intro u v
    rw [hI.cov_h s hsV s hsV u v, covH, min_self]
  have hint : ∀ v : Z4, IntegrableOn (fun t => Klat χ t v / t) (Set.Ioc a N) := fun v =>
    C11_replacedVariance_integrable χ hχ h8 v a N ha0.le
  have e1 : ∫ ω, (h s y ω - h s x ω) ^ 2 ∂P =
      ∫ t in Set.Ioc a N, 2 * (Klat χ t 0 / t - Klat χ t (y - x) / t) := by
    have e : (fun ω => (h s y ω - h s x ω) ^ 2) = fun ω =>
        (h s y ω * h s y ω - h s y ω * h s x ω) - (h s x ω * h s y ω - h s x ω * h s x ω) := by
      funext ω
      ring
    rw [e, integral_sub, integral_sub (hprod y y) (hprod y x), integral_sub (hprod x y) (hprod x x),
      hcov, hcov, hcov, hcov, sub_self y, sub_self x, integral_const_mul,
      integral_sub (hint 0) (hint (y - x))]
    · have hev : (fun t => Klat χ t (x - y) / t) = fun t => Klat χ t (y - x) / t := by
        funext t
        rw [← neg_sub y x, kb_Klat_neg]
      rw [hev]
      ring
    · exact (hprod y y).sub (hprod y x)
    · exact (hprod x y).sub (hprod x x)
  rw [e1]
  obtain ⟨hcub, hcubv⟩ := C11_replacedVariance_cube ha0
  set D : ℝ := max C6 0 * (2 * (M : ℝ)) ^ 2 with hD
  have hD0 : 0 ≤ D := mul_nonneg (le_max_right _ _) (sq_nonneg _)
  have e2 : ∫ t in Set.Ioc a N, 2 * (Klat χ t 0 / t - Klat χ t (y - x) / t) ≤
      ∫ t in Set.Ioc a N, 2 * D * (t ^ 3)⁻¹ := by
    refine setIntegral_mono_on (((hint 0).sub (hint (y - x))).const_mul 2)
      (hcub.const_mul (2 * D)) measurableSet_Ioc fun t ht => ?_
    have ht1 : 1 ≤ t := ha1.trans ht.1.le
    have ht0 : 0 < t := by linarith
    have h1 := ((hC6 t ht1).2 (y - x)).2
    have h2 : Klat χ t 0 - Klat χ t (y - x) ≤ D / t ^ 2 := by
      have h3 : C6 * min 1 (‖toE (y - x)‖ ^ 2 / t ^ 2) ≤
          max C6 0 * (‖toE (y - x)‖ ^ 2 / t ^ 2) :=
        mul_le_mul (le_max_left _ _) (min_le_right _ _) (le_min zero_le_one (by positivity))
          (le_max_right _ _)
      refine h1.trans (h3.trans ?_)
      rw [hD, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hz 2) (le_max_right _ _)) (sq_nonneg _)
    rw [← sub_div, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ two_pos.le
    refine (div_le_div_of_nonneg_right h2 ht0.le).trans (le_of_eq ?_)
    have := ht0.ne'
    field_simp
  refine e2.trans ?_
  rw [integral_const_mul]
  have h4 : (a ^ 2)⁻¹ ≤ Real.exp (2 * K) * Real.exp (-2 * L) := by
    have h5 : Real.exp (L - K) ≤ a := hexp.trans hTa
    have h6' : (a ^ 2)⁻¹ ≤ (Real.exp (L - K) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (Real.exp_nonneg _) h5 2)
    refine h6'.trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]
    congr 1
    push_cast
    ring
  calc 2 * D * ∫ t in Set.Ioc a N, (t ^ 3)⁻¹ ≤ 2 * D * ((a ^ 2)⁻¹ / 2) :=
        mul_le_mul_of_nonneg_left hcubv (mul_nonneg two_pos.le hD0)
    _ = D * (a ^ 2)⁻¹ := by ring
    _ ≤ D * (Real.exp (2 * K) * Real.exp (-2 * L)) := mul_le_mul_of_nonneg_left h4 hD0
    _ = 4 * (M : ℝ) ^ 2 * max C6 0 * Real.exp (2 * K) * Real.exp (-2 * L) := by
        rw [hD]
        ring

end D4
