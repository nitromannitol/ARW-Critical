-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
`|F(x)| ≤ C log(2+|x|)` for all `x`, almost surely (l.342).  The route of the
text (l.343-364) in continuum coordinates: the increments of `F` have variance at
most `C |x-y|²` (eq:pinned) and `F(z)` has variance at most `C log(2+|z|)`; the
oscillation in a unit cube is bounded along the dyadic grids, each point joined
to a parent in the previous grid; a union bound over the cubes finishes.
-/
import D4.Pieces.Scales
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.SubGaussian

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- The two-sided Gaussian tail bound. -/
private lemma S13_pinnedGrowth_tail {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → ℝ) (hY : HasGaussianLaw Y P) (h0 : ∫ ω, Y ω ∂P = 0)
    (v ε : ℝ) (hv : 0 < v) (hYv : ∫ ω, Y ω ^ 2 ∂P ≤ v) (hε : 0 ≤ ε) :
    P {ω | ε ≤ |Y ω|} ≤ ENNReal.ofReal (2 * Real.exp (-ε ^ 2 / (2 * v))) := by
  have hvar : variance Y P ≤ v := by
    rw [variance_of_integral_eq_zero hY.aemeasurable h0]
    exact hYv
  have hlaw : HasLaw Y (gaussianReal 0 (variance Y P).toNNReal) P :=
    ⟨hY.aemeasurable, by rw [hY.map_eq_gaussianReal, h0]⟩
  have hint : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * Y ω)) P := by
    intro t
    have h := integrable_exp_mul_gaussianReal (μ := 0) (v := (variance Y P).toNNReal) t
    rw [← hlaw.map_eq] at h
    exact h.comp_aemeasurable hY.aemeasurable
  have hsub : HasSubgaussianMGF Y v.toNNReal P := by
    refine ⟨hint, fun t => ?_⟩
    rw [mgf_gaussianReal hlaw, zero_mul, zero_add, Real.exp_le_exp,
      Real.coe_toNNReal _ (variance_nonneg _ _), Real.coe_toNNReal _ hv.le]
    gcongr
  have h1 := hsub.measure_ge_le hε
  have h2 := hsub.neg.measure_ge_le hε
  rw [Real.coe_toNNReal _ hv.le] at h1 h2
  have hs : {ω | ε ≤ |Y ω|} ⊆ {ω | ε ≤ Y ω} ∪ {ω | ε ≤ (-Y) ω} := by
    intro ω hω
    rcases le_abs.1 (show ε ≤ |Y ω| from hω) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have h3 : P.real {ω | ε ≤ |Y ω|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * v)) := by
    refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans ?_)
    linarith
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal h3

private lemma S13_pinnedGrowth_summable (f : ℤ → ℝ) (hf : Summable f) (h0 : ∀ n, 0 ≤ f n)
    (m : ℕ) : Summable fun z : Fin m → ℤ => ∏ i, f (z i) := by
  induction m with
  | zero => exact Summable.of_finite
  | succ m ih =>
      have h : Summable fun p : ℤ × (Fin m → ℤ) => f p.1 * ∏ i, f (p.2 i) :=
        Summable.mul_of_nonneg (f := f) (g := fun z : Fin m → ℤ => ∏ i, f (z i)) hf ih
          (fun n => h0 n) fun z => Finset.prod_nonneg fun i _ => h0 _
      refine (Fin.consEquiv fun _ : Fin (m + 1) => ℤ).summable_iff.1 (h.congr fun p => ?_)
      simp only [Function.comp_apply, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
        Fin.cons_succ]

/-- The covariance of `F` through `G w = ∫_1^∞ (1 - κ(w/t)) dt/t`. -/
private lemma S13_pinnedGrowth_cov (χ : ℝ → ℝ) (hc : Continuous (kappa χ))
    (h0 : kappa χ 0 = 1) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ x : E4, 0 ≤ 1 - kappa χ x ∧ 1 - kappa χ x ≤ C * ‖x‖ ^ 2)
    (hχ : ∀ t, 0 ≤ χ t) :
    ∃ G : E4 → ℝ, G 0 = 0 ∧ (∀ x y, pinnedCov χ x y = G x + G y - G (x - y)) ∧
      (∀ w, G w ≤ C * ‖w‖ ^ 2 / 2) ∧ ∀ w, G w ≤ (2 + C) * Real.log (2 + ‖w‖) := by
  -- `|κ| ≤ 1`
  have hk1 : ∀ x : E4, kappa χ x ≤ 1 ∧ -1 ≤ kappa χ x := by
    intro x
    set c : ℝ := 4 * nuStar ^ 2 / (moment χ 4 * (2 * Real.pi) ^ 4) with hcdef
    set I : ℝ := ∫ ξ : E4, χ (‖ξ‖ / 2) with hIdef
    have hcI : c * I = 1 := by
      have := h0
      simp only [kappa, inner_zero_left, Real.cos_zero, one_mul] at this
      exact this
    have hI : Integrable fun ξ : E4 => χ (‖ξ‖ / 2) := by
      by_contra h
      have : I = 0 := integral_undef h
      rw [this, mul_zero] at hcI
      exact zero_ne_one hcI
    have hI0 : 0 ≤ I := integral_nonneg fun ξ => hχ _
    have hc0 : 0 ≤ c := by
      by_contra h
      have : c * I ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le hI0
      linarith
    have hn : ‖∫ ξ : E4, Real.cos (inner ℝ x ξ) * χ (‖ξ‖ / 2)‖ ≤ I := by
      refine norm_integral_le_of_norm_le hI (ae_of_all _ fun ξ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ _)]
      exact mul_le_of_le_one_left (hχ _) (Real.abs_cos_le_one _)
    have hb : |kappa χ x| ≤ 1 := by
      have : |kappa χ x| = c * ‖∫ ξ : E4, Real.cos (inner ℝ x ξ) * χ (‖ξ‖ / 2)‖ := by
        have e : kappa χ x = c * ∫ ξ : E4, Real.cos (inner ℝ x ξ) * χ (‖ξ‖ / 2) := rfl
        rw [e, abs_mul, abs_of_nonneg hc0, Real.norm_eq_abs]
      rw [this, ← hcI]
      exact mul_le_mul_of_nonneg_left hn hc0
    exact ⟨(abs_le.1 hb).2, (abs_le.1 hb).1⟩
  set g : E4 → ℝ → ℝ := fun w t => (1 - kappa χ (t⁻¹ • w)) / t with hg
  have hgb : ∀ w : E4, ∀ t ∈ Set.Ioi (1 : ℝ), 0 ≤ g w t ∧
      g w t ≤ C * ‖w‖ ^ 2 * t ^ (-3 : ℝ) := by
    intro w t ht
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    refine ⟨div_nonneg (hC _).1 ht0.le, ?_⟩
    have h := (hC (t⁻¹ • w)).2
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ht0.le] at h
    have e : t ^ (-3 : ℝ) = (t ^ 3)⁻¹ := by
      rw [Real.rpow_neg ht0.le, ← Real.rpow_natCast]; norm_num
    rw [e, hg]
    simp only
    rw [div_le_iff₀ ht0]
    refine h.trans (le_of_eq ?_)
    field_simp
    try ring
  have hgm : ∀ w : E4, ContinuousOn (g w) (Set.Ioi 0) := by
    intro w
    refine ContinuousOn.div ?_ continuousOn_id fun t ht => (ne_of_gt ht)
    refine continuousOn_const.sub (hc.comp_continuousOn ?_)
    exact (continuousOn_id.inv₀ fun t ht => ne_of_gt ht).smul continuousOn_const
  have hdom : ∀ (w : E4) (T : ℝ), 0 < T →
      IntegrableOn (fun t : ℝ => C * ‖w‖ ^ 2 * t ^ (-3 : ℝ)) (Set.Ioi T) := fun w T hT =>
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hT).const_mul _
  have hgi : ∀ w : E4, IntegrableOn (g w) (Set.Ioi 1) := by
    intro w
    refine (hdom w 1 one_pos).mono' ?_ ?_
    · exact ((hgm w).mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
        measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
      rw [Real.norm_of_nonneg (hgb w t ht).1]
      exact (hgb w t ht).2
  have htail : ∀ (w : E4) (T : ℝ), 1 ≤ T →
      ∫ t in Set.Ioi T, g w t ≤ C * ‖w‖ ^ 2 / (2 * T ^ 2) := by
    intro w T hT
    have hT0 : (0 : ℝ) < T := lt_of_lt_of_le one_pos hT
    calc ∫ t in Set.Ioi T, g w t
        ≤ ∫ t in Set.Ioi T, C * ‖w‖ ^ 2 * t ^ (-3 : ℝ) := by
          refine setIntegral_mono_on ((hgi w).mono_set (Set.Ioi_subset_Ioi hT))
            (hdom w T hT0) measurableSet_Ioi fun t ht => ?_
          exact (hgb w t (lt_of_le_of_lt hT ht)).2
      _ = C * ‖w‖ ^ 2 / (2 * T ^ 2) := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hT0]
          have e : T ^ ((-3 : ℝ) + 1) = (T ^ 2)⁻¹ := by
            rw [show (-3 : ℝ) + 1 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hT0.le,
              Real.rpow_natCast]
          rw [e]
          field_simp
          try ring
  refine ⟨fun w => ∫ t in Set.Ioi 1, g w t, ?_, ?_, ?_, ?_⟩
  · simp [hg, h0]
  · intro x y
    have e : ∀ t : ℝ, (kappa χ (t⁻¹ • (x - y)) - kappa χ (t⁻¹ • x) - kappa χ (t⁻¹ • y) + 1) / t
        = g x t + g y t - g (x - y) t := by
      intro t
      simp only [hg]
      ring
    have i1 : IntegrableOn (fun t => g x t + g y t) (Set.Ioi 1) := (hgi x).add (hgi y)
    simp only [pinnedCov, e]
    rw [integral_sub i1 (hgi (x - y)), integral_add (hgi x) (hgi y)]
  · intro w
    simpa using htail w 1 le_rfl
  · intro w
    set T : ℝ := max 1 ‖w‖ with hT
    have hT1 : 1 ≤ T := le_max_left _ _
    have hT0 : (0 : ℝ) < T := lt_of_lt_of_le one_pos hT1
    have hsplit : ∫ t in Set.Ioi 1, g w t =
        (∫ t in Set.Ioc 1 T, g w t) + ∫ t in Set.Ioi T, g w t := by
      rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        ((hgi w).mono_set Set.Ioc_subset_Ioi_self) ((hgi w).mono_set (Set.Ioi_subset_Ioi hT1)),
        Set.Ioc_union_Ioi_eq_Ioi hT1]
    have hmid : ∫ t in Set.Ioc 1 T, g w t ≤ 2 * Real.log T := by
      have hci : IntervalIntegrable (fun t : ℝ => 2 * t⁻¹) volume 1 T := by
        refine (continuousOn_const.mul (continuousOn_id.inv₀ fun t ht => ?_)).intervalIntegrable
        rw [Set.uIcc_of_le hT1] at ht
        exact ne_of_gt (lt_of_lt_of_le one_pos ht.1)
      have h2 : ∫ t in Set.Ioc 1 T, 2 * t⁻¹ = 2 * Real.log T := by
        rw [← intervalIntegral.integral_of_le hT1, intervalIntegral.integral_const_mul,
          integral_inv_of_pos one_pos hT0, div_one]
      rw [← h2]
      refine setIntegral_mono_on ((hgi w).mono_set Set.Ioc_subset_Ioi_self)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT1).1 hci) measurableSet_Ioc
        fun t ht => ?_
      have ht0 : (0 : ℝ) < t := lt_trans one_pos ht.1
      rw [hg]
      simp only
      rw [← div_eq_mul_inv]
      gcongr
      linarith [(hk1 (t⁻¹ • w)).2]
    have hfar : ∫ t in Set.Ioi T, g w t ≤ C / 2 := by
      refine (htail w T hT1).trans ?_
      rw [div_le_div_iff₀ (by positivity) two_pos]
      have : ‖w‖ ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
      nlinarith [mul_le_mul_of_nonneg_left this hC0]
    have hL : (1 : ℝ) / 2 ≤ Real.log (2 + ‖w‖) := by
      have h2 : Real.log 2 ≤ Real.log (2 + ‖w‖) :=
        Real.log_le_log two_pos (by linarith [norm_nonneg w])
      linarith [Real.log_two_gt_d9]
    have hTL : Real.log T ≤ Real.log (2 + ‖w‖) :=
      Real.log_le_log hT0 (max_le (by linarith [norm_nonneg w]) (by linarith))
    change (∫ t in Set.Ioi 1, g w t) ≤ _
    rw [hsplit]
    nlinarith [mul_le_mul_of_nonneg_left hL hC0]

-- the grids, the two union bounds and the dyadic sum are one long argument
set_option maxHeartbeats 1600000 in
theorem S13_pinnedGrowth_holds (h1 : S07_kappa) : S13_pinnedGrowth := by
  intro χ hχ Ω _ P _ X F hin
  obtain ⟨hkc, hk0, C₀, hC₀⟩ := h1 χ hχ
  set C : ℝ := max C₀ 0 with hCdef
  have hC0 : 0 ≤ C := le_max_right _ _
  have hC : ∀ x : E4, 0 ≤ 1 - kappa χ x ∧ 1 - kappa χ x ≤ C * ‖x‖ ^ 2 := fun x =>
    ⟨(hC₀ x).1, (hC₀ x).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩
  obtain ⟨G, hG0, hGcov, hGsq, hGlog⟩ :=
    S13_pinnedGrowth_cov χ hkc hk0 C hC0 hC hχ.nonneg
  have hF := hin.pinned
  have hF2 : ∀ a : E4, MemLp (F a) 2 P := fun a => (hF.gaussian.hasGaussianLaw_eval a).memLp_two
  have hFi : ∀ a : E4, Integrable (F a) P := fun a => (hF2 a).integrable one_le_two
  have hvar : ∀ a : E4, ∫ ω, F a ω ^ 2 ∂P = 2 * G a := by
    intro a
    simp_rw [sq]
    rw [hF.covariance, hGcov, sub_self, hG0]
    ring
  have hdiff : ∀ a b : E4, ∫ ω, (F a ω - F b ω) ^ 2 ∂P = 2 * G (a - b) := by
    intro a b
    have hm : ∀ a b : E4, Integrable (fun ω => F a ω * F b ω) P := fun a b =>
      (hF2 a).integrable_mul (hF2 b)
    have e : (fun ω => (F a ω - F b ω) ^ 2) = fun ω =>
        (F a ω * F a ω - F a ω * F b ω) - (F a ω * F b ω - F b ω * F b ω) := by
      funext ω; ring
    have i1 : Integrable (fun ω => F a ω * F a ω - F a ω * F b ω) P := (hm a a).sub (hm a b)
    have i2 : Integrable (fun ω => F a ω * F b ω - F b ω * F b ω) P := (hm a b).sub (hm b b)
    rw [e, integral_sub i1 i2, integral_sub (hm a a) (hm a b), integral_sub (hm a b) (hm b b),
      hF.covariance, hF.covariance, hF.covariance, hGcov, hGcov, hGcov, sub_self, sub_self, hG0]
    ring
  -- the constants and the grids
  set A : ℝ := 320 * (C + (2 + C) + 1) with hAdef
  have hA1 : 1 ≤ A := by rw [hAdef]; linarith
  have hAA : A ≤ A ^ 2 := by nlinarith
  set L : (Fin 4 → ℤ) → ℝ := fun z => Real.log (2 + ‖z‖) with hLdef
  have hL : ∀ z, (1 : ℝ) / 2 ≤ L z := by
    intro z
    have h2 : Real.log 2 ≤ L z := Real.log_le_log two_pos (by linarith [norm_nonneg z])
    linarith [Real.log_two_gt_d9]
  set node : (Fin 4 → ℤ) → ℕ → (Fin 4 → ℕ) → E4 := fun z j m =>
    WithLp.toLp 2 (fun i => (z i : ℝ) + (m i : ℝ) / 2 ^ j) with hnode
  set pt : (Fin 4 → ℤ) → E4 := fun z => WithLp.toLp 2 (fun i => (z i : ℝ)) with hpt
  set E : (Fin 4 → ℤ) × ℕ → Set Ω := fun q =>
    ⋃ m : Fin 4 → Fin (2 ^ (q.2 + 1)), {ω | A * L q.1 * (3 / 4) ^ q.2 ≤
      |F (node q.1 (q.2 + 1) fun i => (m i : ℕ)) ω -
        F (node q.1 q.2 fun i => (m i : ℕ) / 2) ω|} with hEdef
  set D : (Fin 4 → ℤ) → Set Ω := fun z => {ω | A * L z ≤ |F (pt z) ω|} with hDdef
  set f : ℤ → ℝ := fun n => ((2 + |(n : ℝ)|) ^ 2)⁻¹ with hfdef
  set W : (Fin 4 → ℤ) → ℝ := fun z => ∏ i, f (z i) with hWdef
  have hf0 : ∀ n, 0 ≤ f n := fun n => by simp only [hfdef]; positivity
  have hfs : Summable f := by
    have h1 : Summable fun n : ℤ => 1 / (n : ℝ) ^ 2 :=
      Real.summable_one_div_int_pow.2 one_lt_two
    refine Summable.of_nonneg_of_le hf0 (fun n => ?_) (h1.add (hasSum_ite_eq (0 : ℤ) (1 :
        ℝ)).summable)
    by_cases hn : n = 0
    · subst hn; norm_num [hfdef]
    · simp only [hn, ite_false, add_zero, hfdef, one_div]
      have h0 : (0 : ℝ) < (n : ℝ) ^ 2 := by
        have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
        positivity
      refine inv_anti₀ h0 ?_
      rw [← sq_abs (n : ℝ)]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
  have hW0 : ∀ z, 0 ≤ W z := fun z => Finset.prod_nonneg fun i _ => hf0 _
  have hWs : Summable W := S13_pinnedGrowth_summable f hfs hf0 4
  have hexpW : ∀ z : Fin 4 → ℤ, Real.exp (-(40 * L z)) ≤ W z := by
    intro z
    have hpos : (0 : ℝ) < 2 + ‖z‖ := by linarith [norm_nonneg z]
    have h1 : Real.exp (-(40 * L z)) ≤ Real.exp (-(8 * L z)) := by
      rw [Real.exp_le_exp]; linarith [hL z]
    have h2 : Real.exp (-(8 * L z)) = ∏ _i : Fin 4, ((2 + ‖z‖) ^ 2)⁻¹ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, ← pow_mul,
        Real.exp_neg, hLdef]
      congr 1
      rw [show (8 : ℝ) = ((2 * 4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hpos]
    refine h1.trans (h2.le.trans ?_)
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
    change ((2 + ‖z‖) ^ 2)⁻¹ ≤ ((2 + |((z i : ℤ) : ℝ)|) ^ 2)⁻¹
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)
    have : |((z i : ℤ) : ℝ)| ≤ ‖z‖ := by
      have := norm_le_pi_norm z i
      rwa [Int.norm_eq_abs] at this
    linarith
  have hgauss : ∀ a b : E4, HasGaussianLaw (F a - F b) P := fun a b =>
    hF.gaussian.hasGaussianLaw_sub
  -- the probabilities of the bad events
  have hPE : ∀ q, P (E q) ≤ ENNReal.ofReal (32 * (W q.1 * (1 / 2) ^ q.2)) := by
    rintro ⟨z, j⟩
    set v : ℝ := (C + 1) * (1 / 4) ^ j with hv
    have hv0 : 0 < v := mul_pos (by linarith) (by positivity)
    have hone : ∀ m : Fin 4 → Fin (2 ^ (j + 1)),
        P {ω | A * L z * (3 / 4) ^ j ≤ |F (node z (j + 1) fun i => (m i : ℕ)) ω -
          F (node z j fun i => (m i : ℕ) / 2) ω|} ≤
          ENNReal.ofReal (2 * (Real.exp (-(40 * L z)) * (1 / 32) ^ j)) := by
      intro m
      set a : E4 := node z (j + 1) fun i => (m i : ℕ) with ha
      set b : E4 := node z j fun i => (m i : ℕ) / 2 with hb
      have hab : ‖a - b‖ ^ 2 ≤ (1 / 4) ^ j := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have hi : ∀ i : Fin 4, ((a - b) i) ^ 2 ≤ (1 / 4) ^ j / 4 := by
          intro i
          have e : (a - b) i = (((m i : ℕ) % 2 : ℕ) : ℝ) / 2 ^ (j + 1) := by
            have h2 : ((m i : ℕ) : ℝ) =
                2 * (((m i : ℕ) / 2 : ℕ) : ℝ) + (((m i : ℕ) % 2 : ℕ) : ℝ) := by
              exact_mod_cast (Nat.div_add_mod (m i : ℕ) 2).symm
            have e0 : (a - b) i = ((z i : ℝ) + ((m i : ℕ) : ℝ) / 2 ^ (j + 1)) -
                ((z i : ℝ) + (((m i : ℕ) / 2 : ℕ) : ℝ) / 2 ^ j) := rfl
            rw [e0, h2, pow_succ (2 : ℝ)]
            ring
          have hr : (((m i : ℕ) % 2 : ℕ) : ℝ) ≤ 1 := by
            exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt _ two_pos)
          rw [e, div_pow]
          have e2 : ((2 : ℝ) ^ (j + 1)) ^ 2 = 4 * 4 ^ j := by
            have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
            rw [← pow_mul, mul_comm (j + 1), pow_mul, h4, pow_succ, mul_comm]
          have h1 : (((m i : ℕ) % 2 : ℕ) : ℝ) ^ 2 ≤ 1 := pow_le_one₀ (Nat.cast_nonneg _) hr
          rw [e2, one_div, inv_pow]
          calc (((m i : ℕ) % 2 : ℕ) : ℝ) ^ 2 / (4 * 4 ^ j)
              ≤ 1 / (4 * 4 ^ j) := by gcongr
            _ = ((4 : ℝ) ^ j)⁻¹ / 4 := by rw [one_div, mul_inv]; ring
        calc ∑ i, ((a - b) i) ^ 2 ≤ ∑ _i : Fin 4, (1 / 4 : ℝ) ^ j / 4 :=
              Finset.sum_le_sum fun i _ => hi i
          _ = (1 / 4) ^ j := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
      have hv2 : ∫ ω, (F a - F b) ω ^ 2 ∂P ≤ v := by
        simp only [Pi.sub_apply]
        rw [hdiff]
        have h := hGsq (a - b)
        have h' := mul_le_mul_of_nonneg_left hab hC0
        have : (0 : ℝ) ≤ (1 / 4) ^ j := by positivity
        rw [hv]
        nlinarith
      have h0 : ∫ ω, (F a - F b) ω ∂P = 0 := by
        simp only [Pi.sub_apply]
        rw [integral_sub (hFi a) (hFi b), hF.centred, hF.centred, sub_zero]
      have hε : 0 ≤ A * L z * (3 / 4) ^ j := by
        have := hL z
        exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
      refine (S13_pinnedGrowth_tail P (F a - F b) (hgauss a b) h0 v _ hv0 hv2 hε).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ two_pos.le))
      have h32 : Real.exp (-(20 * (j : ℝ))) ≤ (1 / 32) ^ j := by
        have h20 : (32 : ℝ) ≤ Real.exp 20 := by
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by
            have := Real.add_one_le_exp (1 : ℝ); linarith
          have h3 : (2 : ℝ) ^ 20 ≤ Real.exp 1 ^ 20 := pow_le_pow_left₀ two_pos.le h2 20
          rw [← Real.exp_nat_mul] at h3
          norm_num at h3
          linarith
        have e : Real.exp (-(20 * (j : ℝ))) = (Real.exp 20)⁻¹ ^ j := by
          rw [inv_pow, ← Real.exp_nat_mul, ← Real.exp_neg]
          congr 1; ring
        rw [e, one_div]
        exact pow_le_pow_left₀ (inv_nonneg.2 (Real.exp_pos _).le)
          (inv_anti₀ (by norm_num) h20) j
      have hbern : 1 + (j : ℝ) ≤ (9 / 4) ^ j := by
        have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 5 / 4 by norm_num) j
        have e : (1 : ℝ) + 5 / 4 = 9 / 4 := by norm_num
        rw [e] at h
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        linarith
      have hexp : 40 * L z * (9 / 4) ^ j ≤ (A * L z * (3 / 4) ^ j) ^ 2 / (2 * v) := by
        have e : (A * L z * (3 / 4) ^ j) ^ 2 / (2 * v) =
            A ^ 2 * L z ^ 2 * (9 / 4) ^ j / (2 * (C + 1)) := by
          have e1 : ((3 / 4 : ℝ) ^ j) ^ 2 = (9 / 4) ^ j * (1 / 4) ^ j := by
            rw [← pow_mul, mul_comm j, pow_mul, ← mul_pow]; norm_num
          rw [mul_pow, mul_pow, e1, hv]
          have : (0 : ℝ) < (1 / 4) ^ j := by positivity
          field_simp
          try ring
        rw [e, le_div_iff₀ (show (0 : ℝ) < 2 * (C + 1) by linarith)]
        have hLz := hL z
        have hAC : 80 * (C + 1) ≤ A ^ 2 * L z := by
          have h1 : 160 * (C + 1) ≤ A ^ 2 := le_trans (by rw [hAdef]; linarith) hAA
          nlinarith [mul_le_mul h1 hLz (by norm_num) (sq_nonneg A)]
        have h9 : (0 : ℝ) ≤ (9 / 4) ^ j := by positivity
        have := mul_le_mul_of_nonneg_right hAC (mul_nonneg (by linarith : 0 ≤ L z) h9)
        nlinarith
      have hjL : 20 * (j : ℝ) + 40 * L z ≤ 40 * L z * (9 / 4) ^ j := by
        have hLz := hL z
        have h1 := mul_le_mul_of_nonneg_left hbern (by linarith : (0 : ℝ) ≤ 40 * L z)
        have h2 := mul_le_mul_of_nonneg_right (show (20 : ℝ) ≤ 40 * L z by linarith)
          (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
        nlinarith
      calc Real.exp (-(A * L z * (3 / 4) ^ j) ^ 2 / (2 * v))
          ≤ Real.exp (-(40 * L z) + -(20 * (j : ℝ))) := by
            rw [Real.exp_le_exp, neg_div]
            linarith
        _ ≤ Real.exp (-(40 * L z)) * (1 / 32) ^ j := by
            rw [Real.exp_add]
            exact mul_le_mul_of_nonneg_left h32 (Real.exp_pos _).le
    refine (measure_iUnion_fintype_le P _).trans ((Finset.sum_le_sum fun m _ => hone m).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (((2 ^ (j + 1)) ^ 4 : ℕ) : ℝ) = 16 * 16 ^ j := by
      push_cast
      have h16 : (2 : ℝ) ^ 4 = 16 := by norm_num
      rw [← pow_mul, mul_comm (j + 1), pow_mul, h16, pow_succ, mul_comm]
    have e2 : (16 : ℝ) ^ j * (1 / 32) ^ j = (1 / 2) ^ j := by
      rw [← mul_pow]; norm_num
    rw [e]
    calc 16 * 16 ^ j * (2 * (Real.exp (-(40 * L z)) * (1 / 32) ^ j))
        = 32 * (Real.exp (-(40 * L z)) * (16 ^ j * (1 / 32) ^ j)) := by ring
      _ ≤ 32 * (W z * (1 / 2) ^ j) := by
          rw [e2]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hexpW z) (by positivity)) (by norm_num)
  have hPD : ∀ z, P (D z) ≤ ENNReal.ofReal (2 * W z) := by
    intro z
    have hLz := hL z
    set v : ℝ := 4 * (2 + C) * L z with hv
    have hv0 : 0 < v := by
      have h1 : 0 < 4 * (2 + C) := by linarith
      exact mul_pos h1 (by linarith)
    have hptn : ‖pt z‖ ≤ 2 * ‖z‖ := by
      have h : ‖pt z‖ ^ 2 ≤ (2 * ‖z‖) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have hi : ∀ i : Fin 4, (pt z i) ^ 2 ≤ ‖z‖ ^ 2 := by
          intro i
          have h1 : |((z i : ℤ) : ℝ)| ≤ ‖z‖ := by
            have := norm_le_pi_norm z i
            rwa [Int.norm_eq_abs] at this
          have e : pt z i = (z i : ℝ) := rfl
          rw [e, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        refine (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h
    have hlog : Real.log (2 + ‖pt z‖) ≤ 2 * L z := by
      have hpos : (0 : ℝ) < 2 + ‖z‖ := by linarith [norm_nonneg z]
      have h1 : Real.log (2 + ‖pt z‖) ≤ Real.log (2 * (2 + ‖z‖)) :=
        Real.log_le_log (by linarith [norm_nonneg (pt z)]) (by linarith)
      rw [Real.log_mul two_ne_zero hpos.ne'] at h1
      have h2 : Real.log 2 ≤ L z := Real.log_le_log two_pos (by linarith [norm_nonneg z])
      have e : Real.log (2 + ‖z‖) = L z := rfl
      linarith
    have hv2 : ∫ ω, F (pt z) ω ^ 2 ∂P ≤ v := by
      rw [hvar, hv]
      have h1 := hGlog (pt z)
      have h2 := mul_le_mul_of_nonneg_left hlog (by linarith : (0 : ℝ) ≤ 2 + C)
      nlinarith
    have hε : 0 ≤ A * L z := mul_nonneg (by linarith) (by linarith)
    refine (S13_pinnedGrowth_tail P (F (pt z)) (hF.gaussian.hasGaussianLaw_eval _)
      (hF.centred _) v _ hv0 hv2 hε).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ two_pos.le))
    refine le_trans ?_ (hexpW z)
    rw [Real.exp_le_exp, neg_div, neg_le_neg_iff, le_div_iff₀ (mul_pos two_pos hv0), hv]
    have h1 : 320 * (2 + C) ≤ A ^ 2 := le_trans (by rw [hAdef]; linarith) hAA
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg (L z))
    nlinarith
  have hsumE : (∑' q, P (E q)) ≠ ∞ := by
    have hs : Summable fun q : (Fin 4 → ℤ) × ℕ => 32 * (W q.1 * (1 / 2) ^ q.2) :=
      (hWs.mul_of_nonneg summable_geometric_two hW0 fun j => by positivity).mul_left _
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hPE)
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun q => mul_nonneg (by norm_num) (mul_nonneg (hW0 _) (by positivity))) hs]
    exact ENNReal.ofReal_ne_top
  have hsumD : (∑' z, P (D z)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hPD)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg two_pos.le (hW0 z))
      (hWs.mul_left 2)]
    exact ENNReal.ofReal_ne_top
  -- the conclusion on the good set
  filter_upwards [ae_finite_setOfPred_mem hsumE, ae_finite_setOfPred_mem hsumD] with ω hE hD
  have hFc := hF.continuous ω
  set B : Set (Fin 4 → ℤ) := Prod.fst '' {q | ω ∈ E q} ∪ {z | ω ∈ D z} with hBdef
  have hBf : B.Finite := (hE.image _).union hD
  have hcube : ∀ z : Fin 4 → ℤ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Metric.closedBall (pt z) 2,
      |F x ω| ≤ M := by
    intro z
    obtain ⟨M, hM⟩ := (isCompact_closedBall (pt z) 2).exists_bound_of_continuousOn
      hFc.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun x hx => le_trans ?_ (le_max_left _ _)⟩
    simpa only [Real.norm_eq_abs] using hM x hx
  choose M hM0 hM using hcube
  set S : ℝ := ∑ z ∈ hBf.toFinset, M z with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun z _ => hM0 z
  refine ⟨10 * A + S / (1 / 2), fun x => ?_⟩
  set z : Fin 4 → ℤ := fun i => ⌊x i⌋ with hz
  set t : Fin 4 → ℝ := fun i => x i - (z i : ℝ) with ht
  have ht0 : ∀ i, 0 ≤ t i := fun i => sub_nonneg.2 (Int.floor_le _)
  have ht1 : ∀ i, t i < 1 := fun i => by
    have := Int.lt_floor_add_one (x i)
    simp only [ht, hz]; linarith
  have hlx : (1 : ℝ) / 2 ≤ Real.log (2 + ‖x‖) := by
    have h2 : Real.log 2 ≤ Real.log (2 + ‖x‖) :=
      Real.log_le_log two_pos (by linarith [norm_nonneg x])
    linarith [Real.log_two_gt_d9]
  by_cases hzB : z ∈ B
  · have hxz : x ∈ Metric.closedBall (pt z) 2 := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h : ‖x - pt z‖ ^ 2 ≤ 2 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have hi : ∀ i : Fin 4, ((x - pt z) i) ^ 2 ≤ 1 := by
          intro i
          have e : (x - pt z) i = t i := rfl
          rw [e]
          exact pow_le_one₀ (ht0 i) (ht1 i).le
        refine (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
      exact (sq_le_sq₀ (norm_nonneg _) two_pos.le).1 h
    have h1 : |F x ω| ≤ S := (hM z x hxz).trans
      (Finset.single_le_sum (fun z _ => hM0 z) (hBf.mem_toFinset.2 hzB))
    have h2 : S ≤ S / (1 / 2) * Real.log (2 + ‖x‖) := by
      have := mul_le_mul_of_nonneg_left hlx (show 0 ≤ S / (1 / 2) from div_nonneg hS0 (by norm_num))
      linarith
    have h3 : 0 ≤ 10 * A * Real.log (2 + ‖x‖) :=
      mul_nonneg (by linarith) (by linarith)
    rw [add_mul]
    linarith
  · have hzD : ω ∉ D z := fun h => hzB (Or.inr h)
    have hzE : ∀ j, ω ∉ E (z, j) := fun j h => hzB (Or.inl ⟨(z, j), h, rfl⟩)
    set m : ℕ → Fin 4 → ℕ := fun j i => ⌊t i * 2 ^ j⌋₊ with hm
    set y : ℕ → E4 := fun j => node z j (m j) with hy
    have hm0 : y 0 = pt z := by
      have : ∀ i, m 0 i = 0 := fun i => by
        simp only [hm, pow_zero, mul_one]
        exact Nat.floor_eq_zero.2 (ht1 i)
      simp only [hy, hnode, hpt, this, Nat.cast_zero, zero_div, add_zero]
    have hstep : ∀ j, |F (y (j + 1)) ω - F (y j) ω| ≤ A * L z * (3 / 4) ^ j := by
      intro j
      have hlt : ∀ i, m (j + 1) i < 2 ^ (j + 1) := by
        intro i
        refine (Nat.floor_lt (mul_nonneg (ht0 i) (by positivity))).2 ?_
        push_cast
        exact mul_lt_of_lt_one_left (by positivity) (ht1 i)
      have hhalf : (fun i => m (j + 1) i / 2) = m j := by
        funext i
        have e : t i * 2 ^ j = t i * 2 ^ (j + 1) / ((2 : ℕ) : ℝ) := by
          rw [pow_succ]; push_cast; ring
        simp only [hm]
        rw [e, Nat.floor_div_natCast]
      have h := hzE j
      simp only [hEdef, Set.mem_iUnion, not_exists] at h
      have h' : ¬ (A * L z * (3 / 4) ^ j ≤ |F (node z (j + 1) (m (j + 1))) ω -
          F (node z j fun i => m (j + 1) i / 2) ω|) := h fun i => ⟨m (j + 1) i, hlt i⟩
      rw [hhalf, not_le] at h'
      exact h'.le
    have hsum : ∀ n, |F (y n) ω| ≤ A * L z + ∑ j ∈ Finset.range n, A * L z * (3 / 4) ^ j := by
      intro n
      induction n with
      | zero =>
          rw [hm0, Finset.sum_range_zero, add_zero]
          exact (not_le.1 hzD).le
      | succ n ih =>
          rw [Finset.sum_range_succ, ← add_assoc]
          have h := abs_sub_abs_le_abs_sub (F (y (n + 1)) ω) (F (y n) ω)
          linarith [hstep n]
    have hu : 0 ≤ A * L z := mul_nonneg (by linarith) (by linarith [hL z])
    have h5 : ∀ n, |F (y n) ω| ≤ 5 * (A * L z) := by
      intro n
      refine (hsum n).trans ?_
      have hg : ∑ j ∈ Finset.range n, (3 / 4 : ℝ) ^ j ≤ 4 := by
        have h := geom_sum_mul_neg (3 / 4 : ℝ) n
        have : (0 : ℝ) ≤ (3 / 4) ^ n := by positivity
        nlinarith
      rw [← Finset.mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left hg hu]
    have hlim : Tendsto y atTop (𝓝 x) := by
      have h : Tendsto (fun n => fun i => (z i : ℝ) + (m n i : ℝ) / 2 ^ n) atTop
          (𝓝 (fun i => x i)) := by
        refine tendsto_pi_nhds.2 fun i => ?_
        have h2 : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
          tendsto_pow_atTop_atTop_of_one_lt one_lt_two
        have h3 := (tendsto_nat_floor_mul_div_atTop (ht0 i)).comp h2
        have e : (z i : ℝ) + t i = x i := by simp only [ht]; ring
        rw [← e]
        exact h3.const_add _
      exact ((PiLp.continuous_toLp 2 fun _ : Fin 4 => ℝ).tendsto _).comp h
    have hx : |F x ω| ≤ 5 * (A * L z) :=
      le_of_tendsto' (((hFc.tendsto x).comp hlim).abs) h5
    have hLx : L z ≤ 2 * Real.log (2 + ‖x‖) := by
      have hzx : ‖z‖ ≤ ‖x‖ + 1 := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
        have h1 : |x i| ≤ ‖x‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
        have h2 : |((z i : ℤ) : ℝ) - x i| ≤ 1 := by
          rw [abs_sub_comm, abs_of_nonneg (ht0 i)]; exact (ht1 i).le
        rw [Int.norm_eq_abs]
        have h3 := abs_sub_abs_le_abs_sub ((z i : ℤ) : ℝ) (x i)
        linarith
      have h1 : L z ≤ Real.log ((2 + ‖x‖) ^ 2) := by
        refine Real.log_le_log (by linarith [norm_nonneg z]) ?_
        nlinarith [norm_nonneg x]
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have h2 : 0 ≤ S / (1 / 2) * Real.log (2 + ‖x‖) :=
      mul_nonneg (div_nonneg hS0 (by norm_num)) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left hLx (show 0 ≤ 5 * A by linarith)
    rw [add_mul]
    nlinarith

end D4
