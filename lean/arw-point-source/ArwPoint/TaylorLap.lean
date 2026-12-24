/-
The generator of the walk on a smooth function with compact support, sampled on `R⁻¹ ℤ^d`, is
`-Δ / (2 d R^2)` up to an error of order `R^{-3}`.
-/
import ArwPoint.PiecesB

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwStacks

namespace ArwPoint

/-- The symmetric second difference, when the second derivative is Lipschitz at `0`. -/
theorem abs_second_difference_le (g g1 g2 : ℝ → ℝ) (M h : ℝ) (hM : 0 ≤ M) (hh : 0 ≤ h)
    (h1 : ∀ t, HasDerivAt g (g1 t) t) (h2 : ∀ t, HasDerivAt g1 (g2 t) t)
    (hlip : ∀ t, |g2 t - g2 0| ≤ M * |t|) :
    |g h + g (-h) - 2 * g 0 - h ^ 2 * g2 0| ≤ 2 * M * h ^ 3 := by
  have hq1 : ∀ t, HasDerivAt (fun t => g1 t - g1 (-t) - 2 * t * g2 0)
      (g2 t + g2 (-t) - 2 * g2 0) t := by
    intro t
    have hn := (h2 (-t)).comp t (hasDerivAt_neg t)
    refine (((h2 t).sub hn).sub (((hasDerivAt_id t).const_mul 2).mul_const (g2 0))).congr_deriv ?_
    ring
  have hq : ∀ t, HasDerivAt (fun t => g t + g (-t) - 2 * g 0 - t ^ 2 * g2 0)
      (g1 t - g1 (-t) - 2 * t * g2 0) t := by
    intro t
    have hn := (h1 (-t)).comp t (hasDerivAt_neg t)
    refine ((((h1 t).add hn).sub_const (2 * g 0)).sub
      ((hasDerivAt_pow 2 t).mul_const (g2 0))).congr_deriv ?_
    push_cast
    ring
  have hb1 : ∀ t ∈ Set.Icc (0 : ℝ) h, ‖g1 t - g1 (-t) - 2 * t * g2 0‖ ≤ 2 * M * h ^ 2 := by
    intro t ht
    have hbound : ∀ s ∈ Set.Ico (0 : ℝ) h, ‖g2 s + g2 (-s) - 2 * g2 0‖ ≤ 2 * M * h := by
      intro s hs
      have a := hlip s
      have b := hlip (-s)
      rw [abs_neg] at b
      rw [abs_of_nonneg hs.1] at a b
      have c := mul_le_mul_of_nonneg_left hs.2.le hM
      rw [Real.norm_eq_abs, show g2 s + g2 (-s) - 2 * g2 0
        = (g2 s - g2 0) + (g2 (-s) - g2 0) by ring]
      exact (abs_add_le _ _).trans (by linarith)
    have := norm_image_sub_le_of_norm_deriv_le_segment' (fun s _ => (hq1 s).hasDerivWithinAt)
      hbound t ht
    simp only [neg_zero, sub_self, mul_zero, zero_mul, sub_zero] at this
    refine this.trans ?_
    have h3 := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 2 * M * h by positivity)
    linarith
  have := norm_image_sub_le_of_norm_deriv_le_segment' (fun s _ => (hq s).hasDerivWithinAt)
    (fun s hs => hb1 s (Set.Ico_subset_Icc_self hs)) h (Set.right_mem_Icc.2 hh)
  rw [Real.norm_eq_abs] at this
  have e0 : g 0 + g (-0) - 2 * g 0 - (0 : ℝ) ^ 2 * g2 0 = 0 := by
    rw [neg_zero]
    ring
  rw [e0, sub_zero, sub_zero] at this
  refine this.trans_eq ?_
  ring

theorem TaylorLap_holds : TaylorLap := by
  intro d hd φ hφ hsupp
  have h3c : Continuous (iteratedFDeriv ℝ 3 φ) :=
    hφ.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 (le_top : (3 : ℕ∞) ≤ ⊤))
  obtain ⟨M, hM⟩ := (hsupp.iteratedFDeriv 3).exists_bound_of_continuous h3c
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have h2d : Differentiable ℝ (iteratedFDeriv ℝ 2 φ) :=
    hφ.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top 2))
  have hlip : ∀ a b : E d, ‖iteratedFDeriv ℝ 2 φ b - iteratedFDeriv ℝ 2 φ a‖ ≤ M * ‖b - a‖ :=
    fun a b => convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => h2d x)
      (fun x _ => by rw [norm_fderiv_iteratedFDeriv]; exact hM x) (Set.mem_univ a)
      (Set.mem_univ b)
  have hd1 : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hd2 : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).differentiable one_ne_zero
  refine ⟨M, fun R hR y => ?_⟩
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  set x := scaled R y with hx
  set h : ℝ := 1 / R with hh
  have hh0 : 0 ≤ h := by positivity
  set v : Fin d → E d := fun i => EuclideanSpace.single i 1 with hv
  have hTaylor : ∀ i, |φ (x + h • v i) + φ (x + (-h) • v i) - 2 * φ x
      - h ^ 2 * iteratedFDeriv ℝ 2 φ x ![v i, v i]| ≤ 2 * M * h ^ 3 := by
    intro i
    have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • v i) (v i) t := fun t => by
      simpa using ((hasDerivAt_id t).smul_const (v i)).const_add x
    have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => φ (x + t • v i))
        (fderiv ℝ φ (x + t • v i) (v i)) t := fun t =>
      (hd1 _).hasFDerivAt.comp_hasDerivAt t (hline t)
    have h2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => fderiv ℝ φ (x + t • v i) (v i))
        (iteratedFDeriv ℝ 2 φ (x + t • v i) ![v i, v i]) t := fun t => by
      have := ((hd2 _).hasFDerivAt.comp_hasDerivAt t (hline t)).clm_apply
        (hasDerivAt_const t (v i))
      simpa [iteratedFDeriv_two_apply] using this
    have hl : ∀ t : ℝ, |iteratedFDeriv ℝ 2 φ (x + t • v i) ![v i, v i]
        - iteratedFDeriv ℝ 2 φ (x + (0 : ℝ) • v i) ![v i, v i]| ≤ M * |t| := by
      intro t
      have hnorm : ‖v i‖ = 1 := by simp [hv]
      rw [zero_smul, add_zero, ← Real.norm_eq_abs, ← _root_.sub_apply]
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hnorm, mul_one]
      refine (hlip x (x + t • v i)).trans_eq ?_
      rw [add_sub_cancel_left, norm_smul, hnorm, mul_one, Real.norm_eq_abs]
    have := abs_second_difference_le _ _ _ M h hM0 hh0 h1 h2 hl
    simpa only [zero_smul, add_zero] using this
  have hnbr : ∀ (i : Fin d) (b : Bool),
      scaled R (nbr y (i, b)) = x + (if b then h else -h) • v i := by
    intro i b
    ext j
    change ((nbr y (i, b) j : ℤ) : ℝ) / R = (y j : ℝ) / R + (if b then h else -h) * v i j
    simp only [nbr, hv, PiLp.single_apply]
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, ite_eq_left rfl]
      cases b <;> simp [hh] <;> ring
    · rw [Function.update_of_ne hj, ite_eq_right hj, mul_zero, add_zero]
  have hlap : Laplacian.laplacian φ x = ∑ i, iteratedFDeriv ℝ 2 φ x ![v i, v i] := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
      (EuclideanSpace.basisFun (Fin d) ℝ)]
    simp only [EuclideanSpace.basisFun_apply, hv]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hkey : lapR (fun z => φ (scaled R z)) y
        + Laplacian.laplacian φ x / (2 * d * (R : ℝ) ^ 2)
      = -(∑ i, (φ (x + h • v i) + φ (x + (-h) • v i) - 2 * φ x
          - h ^ 2 * iteratedFDeriv ℝ 2 φ x ![v i, v i])) / (2 * d) := by
    unfold lapR nbrAvg
    rw [Fintype.sum_prod_type, hlap]
    simp only [Fintype.sum_bool, hnbr, ite_true, Bool.false_eq_true, ite_false, ← hx]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    rw [hh]
    field_simp
    ring
  rw [hkey, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * d),
    div_le_iff₀ (by positivity)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => hTaylor i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hh]
  ring

end ArwPoint
