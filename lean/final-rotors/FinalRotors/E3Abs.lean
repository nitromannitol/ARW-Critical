/-
Symmetry in final rotors, the trial potential lemma for one row: the equation for `X` (`e3_contract`) and the
primitive `G` with the bound for the derivative in `X` (`e3_lip`); then the lemma for one row (`e3_abstract`).
-/
import FinalRotors.E3

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex MeasureTheory
open scoped Topology

namespace E3Abs

theorem Wtail_nonneg (γ : ℝ) (y t : ℂ) : 0 ≤ Wtail γ y t := (Real.exp_pos _).le

/-- The tail weight changes by a bounded factor when the phase moves by at most one. -/
theorem Wtail_le {y y0 : ℂ} (h : ‖y - y0‖ ≤ 1) (t : ℂ) :
    Wtail (1 / 32) y t ≤ Real.exp (1 / 16) * Wtail (1 / 32) y0 t := by
  unfold Wtail
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 : |y.re - y0.re| ≤ 1 := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans h
  have h2 : |y.im - y0.im| ≤ 1 := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans h
  have a := abs_sub_le t.re y.re y0.re
  have b := abs_sub_le t.im y.im y0.im
  linarith

theorem norm_toC_unitStep (j : Fin 2) : ‖toC (unitStep j)‖ = 1 := by
  fin_cases j
  · have : toC (unitStep (0 : Fin 2)) = 1 := by
      apply Complex.ext <;> simp [toC, unitStep]
    simp [this]
  · have : toC (unitStep (1 : Fin 2)) = I := by
      apply Complex.ext <;> simp [toC, unitStep]
    simp [this]

section

variable {Pos A : Type} {d : TData Pos A} {Cw Ct Cu CU σ : ℝ} {s : Scale} {qc β z R : ℂ}

theorem sval_pos (hσ : 0 < σ) : 0 < sval σ s := by
  cases s <;> simp [sval, hσ]

theorem le_sval (hσ : σ ≤ 1) : σ ≤ sval σ s := by
  cases s <;> simp [sval] <;> linarith

theorem tails32 (h : THyp d Cw Ct Cu CU σ s qc β z R) (y : ℂ) :
    Summable (fun a => Wtail (1 / 32) y (d.tw a) * (1 + ‖d.tw a - y‖) ^ 2) ∧
      ∑' a, Wtail (1 / 32) y (d.tw a) * (1 + ‖d.tw a - y‖) ^ 2 ≤ |Ct| := by
  obtain ⟨h1, h2⟩ := h.tails (1 / 32) (Or.inl rfl) y
  exact ⟨h1, h2.trans (le_abs_self _)⟩

theorem w_le (h : THyp d Cw Ct Cu CU σ s qc β z R) (hσ : 0 < σ) (y : ℂ) (a : A) :
    d.w y a ≤ |Cw| * Wtail (1 / 32) y (d.tw a) ∧
      ‖fderiv ℝ (fun v => d.w v a) y‖ ≤ |Cw| * Wtail (1 / 32) y (d.tw a) / sval σ s := by
  have h1 := (h.w_tail (1 / 32) (Or.inl rfl) y a).trans
    (mul_le_mul_of_nonneg_right (le_abs_self Cw) (Wtail_nonneg _ _ _))
  have hs : 0 < sval σ s := sval_pos hσ
  have h2 : 0 ≤ sval σ s * ‖fderiv ℝ (fun v => d.w v a) y‖ := mul_nonneg hs.le (norm_nonneg _)
  have h3 := h.w_nonneg y a
  refine ⟨by linarith, ?_⟩
  rw [le_div_iff₀ hs]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A series `∑ w_a(y) c_a` with coefficients that grow at most linearly may be differentiated term by
term, and the derivative is of size `1/s`. -/
theorem deriv_series (h : THyp d Cw Ct Cu CU σ s qc β z R) (hσ : 0 < σ) (y0 : ℂ) (c : A → E) (B : ℝ)
    (hB : 0 ≤ B) (hc : ∀ a, ‖c a‖ ≤ B * (1 + ‖d.tw a - y0‖)) :
    Summable (fun a => d.w y0 a • c a) ∧
    Summable (fun a => (fderiv ℝ (fun v => d.w v a) y0).smulRight (c a)) ∧
    HasFDerivAt (fun y => ∑' a, d.w y a • c a)
      (∑' a, (fderiv ℝ (fun v => d.w v a) y0).smulRight (c a)) y0 ∧
    ∀ η : ℂ, ‖∑' a, fderiv ℝ (fun v => d.w v a) y0 η • c a‖ ≤ |Cw| * B * |Ct| / sval σ s * ‖η‖ := by
  have hs : 0 < sval σ s := sval_pos hσ
  obtain ⟨hsum, hle⟩ := tails32 h y0
  set T : A → ℝ := fun a => Wtail (1 / 32) y0 (d.tw a) * (1 + ‖d.tw a - y0‖) ^ 2 with hT
  have hT0 : ∀ a, 0 ≤ T a := fun a => mul_nonneg (Wtail_nonneg _ _ _) (sq_nonneg _)
  have hWc : ∀ a, Wtail (1 / 32) y0 (d.tw a) * ‖c a‖ ≤ B * T a := by
    intro a
    have h1 : (1 : ℝ) ≤ 1 + ‖d.tw a - y0‖ := le_add_of_nonneg_right (norm_nonneg _)
    have h2 : ‖c a‖ ≤ B * (1 + ‖d.tw a - y0‖) ^ 2 :=
      (hc a).trans (mul_le_mul_of_nonneg_left (le_self_pow₀ h1 two_ne_zero) hB)
    refine (mul_le_mul_of_nonneg_left h2 (Wtail_nonneg _ _ _)).trans_eq ?_
    simp only [hT]
    ring
  have hf0 : Summable (fun a => d.w y0 a • c a) := by
    refine Summable.of_norm_bounded ((hsum.mul_left B).mul_left |Cw|) fun a => ?_
    rw [norm_smul, Real.norm_of_nonneg (h.w_nonneg y0 a)]
    refine (mul_le_mul_of_nonneg_right (w_le h hσ y0 a).1 (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hWc a) (abs_nonneg _)
  have hder : ∀ y, ‖y - y0‖ ≤ 1 → ∀ a, ‖(fderiv ℝ (fun v => d.w v a) y).smulRight (c a)‖
      ≤ |Cw| * Real.exp (1 / 16) / sval σ s * (B * T a) := by
    intro y hy a
    rw [ContinuousLinearMap.norm_smulRight_apply]
    have h1 := (w_le h hσ y a).2
    have h2 : |Cw| * Wtail (1 / 32) y (d.tw a) / sval σ s
        ≤ |Cw| * Real.exp (1 / 16) / sval σ s * Wtail (1 / 32) y0 (d.tw a) := by
      rw [div_mul_eq_mul_div, mul_assoc]
      gcongr
      exact Wtail_le hy _
    refine (mul_le_mul_of_nonneg_right (h1.trans h2) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hWc a) (by positivity)
  have hu : Summable (fun a => |Cw| * Real.exp (1 / 16) / sval σ s * (B * T a)) :=
    (hsum.mul_left B).mul_left _
  have hsd : Summable (fun a => (fderiv ℝ (fun v => d.w v a) y0).smulRight (c a)) :=
    Summable.of_norm_bounded hu fun a => hder y0 (by simp) a
  have hD : HasFDerivAt (fun y => ∑' a, d.w y a • c a)
      (∑' a, (fderiv ℝ (fun v => d.w v a) y0).smulRight (c a)) y0 := by
    refine hasFDerivAt_tsum_of_isPreconnected (f := fun a y => d.w y a • c a)
      (f' := fun a y => (fderiv ℝ (fun v => d.w v a) y).smulRight (c a)) hu (Metric.isOpen_ball (x := y0) (ε := 1))
      (convex_ball y0 1).isPreconnected (fun a y _ => (h.w_diff y a).hasFDerivAt.smul_const (c a))
      (fun a y hy => hder y ?_ a) (Metric.mem_ball_self one_pos) hf0 (Metric.mem_ball_self one_pos)
    rw [Metric.mem_ball, dist_eq_norm] at hy
    exact hy.le
  refine ⟨hf0, hsd, hD, fun η => ?_⟩
  have hb : ∀ a, ‖fderiv ℝ (fun v => d.w v a) y0 η • c a‖ ≤ |Cw| * B / sval σ s * ‖η‖ * T a := by
    intro a
    rw [norm_smul]
    have h1 : ‖fderiv ℝ (fun v => d.w v a) y0 η‖ ≤ |Cw| * Wtail (1 / 32) y0 (d.tw a) / sval σ s * ‖η‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (w_le h hσ y0 a).2 (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans ?_
    have h2 := mul_le_mul_of_nonneg_left (hWc a) (show 0 ≤ |Cw| / sval σ s * ‖η‖ by positivity)
    calc |Cw| * Wtail (1 / 32) y0 (d.tw a) / sval σ s * ‖η‖ * ‖c a‖
        = |Cw| / sval σ s * ‖η‖ * (Wtail (1 / 32) y0 (d.tw a) * ‖c a‖) := by ring
      _ ≤ |Cw| / sval σ s * ‖η‖ * (B * T a) := h2
      _ = |Cw| * B / sval σ s * ‖η‖ * T a := by ring
  refine (tsum_of_norm_bounded (hsum.hasSum.mul_left (|Cw| * B / sval σ s * ‖η‖)) hb).trans ?_
  refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_
  ring

omit [CompleteSpace E] in
/-- The derivative applied to a vector. -/
theorem deriv_apply {y0 : ℂ} {c : A → E}
    (hs : Summable (fun a => (fderiv ℝ (fun v => d.w v a) y0).smulRight (c a))) (η : ℂ) :
    (∑' a, (fderiv ℝ (fun v => d.w v a) y0).smulRight (c a)) η = ∑' a, fderiv ℝ (fun v => d.w v a) y0 η • c a := by
  have := (ContinuousLinearMap.apply ℝ E η).map_tsum hs
  simpa using this

/-- The derivatives of the weights add up to zero. -/
theorem deriv_one (h : THyp d Cw Ct Cu CU σ s qc β z R) (hσ : 0 < σ) (y0 η : ℂ) :
    HasSum (fun a => fderiv ℝ (fun v => d.w v a) y0 η) 0 := by
  obtain ⟨_, h2, h3, _⟩ := deriv_series h hσ y0 (fun _ => (1 : ℝ)) 1 zero_le_one (fun a => by
    rw [norm_one, one_mul]
    exact le_add_of_nonneg_right (norm_nonneg _))
  have e : (fun y => ∑' a, d.w y a • (1 : ℝ)) = fun _ => (1 : ℝ) := by
    funext y
    simp only [smul_eq_mul, mul_one]
    exact (h.w_sum y).tsum_eq
  rw [e] at h3
  have h4 := h3.unique (hasFDerivAt_const (1 : ℝ) y0)
  have h5 := h2.hasSum
  rw [h4] at h5
  have h6 := h5.mapL (ContinuousLinearMap.apply ℝ ℝ η)
  simpa using h6

theorem norm_Bc (h : THyp d Cw Ct Cu CU σ s qc β z R) (a : A) (p : Pos) : ‖d.Bc a p‖ ≤ 4 * |Cu| := by
  have hj : ∀ j, |d.U (d.nxt j a) p - d.U a p| ≤ 2 * |Cu| := by
    intro j
    refine (h.U_lip _ _ p).trans ?_
    rw [h.tw_nxt, add_sub_cancel_left, norm_toC_unitStep]
    linarith [le_abs_self Cu]
  unfold TData.Bc
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  linarith [hj 0, hj 1]

end

end E3Abs

open E3Abs

theorem e3_contract_holds : e3_contract := by
  intro Cw Ct Cu CU
  set K : ℝ := |Cw| * (4 * |Cu|) * |Ct| with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨4 * |Cu|, 1 / (4 * K + 1), by positivity, fun σ hσ hσσ Pos A d s qc β z R h => ?_⟩
  have hσ1 : σ ≤ 1 := hσσ.trans ((div_le_one (by positivity)).2 (by linarith))
  have hKσ : 4 * K * σ ≤ 1 := by
    have := (le_div_iff₀ (show 0 < 4 * K + 1 by positivity)).1 hσσ
    nlinarith
  have hs : 0 < sval σ s := sval_pos hσ
  have hsum : ∀ p X, Summable (fun a => d.w (d.yv qc β z R p X) a • d.Bc a p) := by
    intro p X
    refine (deriv_series h hσ _ (fun a => d.Bc a p) (4 * |Cu|) (by positivity) fun a => ?_).1
    exact (norm_Bc h a p).trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (norm_nonneg _)))
  have hPhi : ∀ p X, d.Phi qc β z R p X = -∑' a, d.w (d.yv qc β z R p X) a • d.Bc a p := by
    intro p X
    simp only [TData.Phi, Complex.real_smul]
  have hbound : ∀ p X, ‖d.Phi qc β z R p X‖ ≤ 4 * |Cu| := by
    intro p X
    rw [hPhi, norm_neg]
    refine (tsum_of_norm_bounded ((h.w_sum (d.yv qc β z R p X)).mul_right (4 * |Cu|)) fun a => ?_).trans_eq
      (one_mul _)
    rw [norm_smul, Real.norm_of_nonneg (h.w_nonneg _ a)]
    exact mul_le_mul_of_nonneg_left (norm_Bc h a p) (h.w_nonneg _ a)
  have hlipy : ∀ p (y y' : ℂ), ‖(∑' a, d.w y' a • d.Bc a p) - ∑' a, d.w y a • d.Bc a p‖
      ≤ K / sval σ s * ‖y' - y‖ := by
    intro p y y'
    have key : ∀ x : ℂ, HasFDerivAt (fun y => ∑' a, d.w y a • d.Bc a p)
        (∑' a, (fderiv ℝ (fun v => d.w v a) x).smulRight (d.Bc a p)) x ∧
        ‖∑' a, (fderiv ℝ (fun v => d.w v a) x).smulRight (d.Bc a p)‖ ≤ K / sval σ s := by
      intro x
      have hB : ∀ a, ‖d.Bc a p‖ ≤ 4 * |Cu| * (1 + ‖d.tw a - x‖) := fun a =>
        (norm_Bc h a p).trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (norm_nonneg _)))
      obtain ⟨_, h2, h3, h4⟩ := deriv_series h hσ x (fun a => d.Bc a p) (4 * |Cu|) (by positivity) hB
      refine ⟨h3, ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hK0 hs.le) fun η => ?_⟩
      rw [deriv_apply h2]
      exact h4 η
    exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun x _ => (key x).1.hasFDerivWithinAt)
      (fun x _ => (key x).2) (Set.mem_univ y) (Set.mem_univ y')
  have hlip : ∀ p X Y, ‖d.Phi qc β z R p Y - d.Phi qc β z R p X‖ ≤ 1 / 2 * ‖Y - X‖ := by
    intro p X Y
    rw [hPhi, hPhi, neg_sub_neg, norm_sub_rev]
    refine (hlipy p _ _).trans ?_
    have hy : d.yv qc β z R p Y - d.yv qc β z R p X = -(β * (starRingEnd ℂ) (Y - X)) := by
      unfold TData.yv
      rw [map_sub]
      ring
    rw [hy, norm_neg, norm_mul, Complex.norm_conj, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [div_mul_eq_mul_div, div_le_iff₀ hs]
    have h1 := mul_le_mul_of_nonneg_left h.eps_hi hK0
    have h2 := le_sval (s := s) hσ1
    have h3 : 4 * K * σ * σ ^ 2 ≤ 1 * σ ^ 2 := mul_le_mul_of_nonneg_right hKσ (sq_nonneg _)
    have h4 : σ ^ 2 ≤ 1 := pow_le_one₀ hσ.le hσ1
    have h5 : 4 * K * σ ^ 2 * σ ≤ σ := by
      have := mul_le_mul_of_nonneg_right hKσ (sq_nonneg σ)
      have h6 : σ ^ 2 ≤ σ := by nlinarith
      nlinarith
    nlinarith
  have hc : ∀ p, ContractingWith (1 / 2 : NNReal) (d.Phi qc β z R p) := by
    intro p
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun X Y => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    simpa using hlip p Y X
  set X : Pos → ℂ := fun p => ContractingWith.fixedPoint _ (hc p) with hX
  have hfix : ∀ p, d.Phi qc β z R p (X p) = X p := fun p => (hc p).fixedPoint_isFixedPt
  refine ⟨X, fun p => (hfix p).symm, fun p => ?_, fun p Y => ?_⟩
  · rw [← hfix p]
    exact hbound _ _
  · have h1 := hlip p (X p) Y
    have h2 := norm_sub_le_norm_sub_add_norm_sub Y (d.Phi qc β z R p Y) (X p)
    have h3 : d.Phi qc β z R p Y - X p = d.Phi qc β z R p Y - d.Phi qc β z R p (X p) := by rw [hfix]
    rw [h3] at h2
    linarith

/-- The primitive `G`, and the two terms that it leaves in the derivative. -/
theorem E3Abs.exists_G {Pos A : Type} {d : TData Pos A} {Cw Ct Cu CU σ : ℝ} {s : Scale} {qc β z R : ℂ}
    (h : THyp d Cw Ct Cu CU σ s qc β z R) (hσ : 0 < σ) (hσ2 : σ ≤ 1 / 2) :
    ∃ (G : ℂ → ℝ) (DG : ℂ → (ℂ →L[ℝ] ℝ)), (∀ y, |G y| ≤ 4 / ‖β‖) ∧ (∀ y, HasFDerivAt G (DG y) y) ∧
      ∀ y η : ℂ, |((∑' a, (d.w y a : ℂ) * (d.t a - y)) * (starRingEnd ℂ) η).re + DG y (-(β * (starRingEnd ℂ) η))|
        ≤ 4 * σ ^ 2 * ‖η‖ := by
  have hβ : 0 < ‖β‖ := lt_of_lt_of_le (pow_pos hσ 3) h.eps_lo
  rcases h.S with hS | ⟨him, φ₁, φ₂, c1, c2, p1, p2, m1, m2, b1, b2, hS⟩
  · refine ⟨fun _ => 0, fun _ => 0, fun y => ?_, fun y => hasFDerivAt_const _ _, fun y η => ?_⟩
    · rw [abs_zero]
      positivity
    · rw [(hS y).tsum_eq]
      simp only [zero_mul, Complex.zero_re, _root_.zero_apply, add_zero, abs_zero]
      positivity
  have hσσ : σ ^ 2 ≤ 1 / 4 := by nlinarith
  have hbr : ‖β‖ / 2 ≤ |β.re| := by
    have h1 := Complex.norm_le_abs_re_add_abs_im β
    have h2 := mul_le_mul_of_nonneg_right hσσ hβ.le
    linarith
  have hbr0 : β.re ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hbr
    linarith
  have prim : ∀ φ : ℝ → ℝ, Continuous φ → Function.Periodic φ 1 → (∫ u in (0 : ℝ)..1, φ u) = 0 →
      (∀ u, |φ u| ≤ 1) → ∀ u, |∫ v in (0 : ℝ)..u, φ v| ≤ 1 := by
    intro φ c p m b u
    have hi : ∀ a b : ℝ, IntervalIntegrable φ volume a b := fun a b => c.intervalIntegrable a b
    have hper : Function.Periodic (fun u => ∫ v in (0 : ℝ)..u, φ v) 1 := by
      intro x
      show (∫ v in (0 : ℝ)..(x + 1), φ v) = ∫ v in (0 : ℝ)..x, φ v
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x (x + 1)),
        p.intervalIntegral_add_eq x 0, zero_add, m, add_zero]
    have e : (∫ v in (0 : ℝ)..u, φ v) = ∫ v in (0 : ℝ)..Int.fract u, φ v := by
      have := hper.sub_int_mul_eq (x := u) ⌊u⌋
      rw [mul_one, Int.self_sub_floor] at this
      exact this.symm
    rw [e, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun v _ => ?_).trans ?_
    · exact b v
    · rw [one_mul, sub_zero, abs_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le
  refine ⟨fun y => ((∫ v in (0 : ℝ)..y.re, φ₁ v) - ∫ v in (0 : ℝ)..y.im, φ₂ v) / β.re,
    fun y => (β.re)⁻¹ • (φ₁ y.re • Complex.reCLM - φ₂ y.im • Complex.imCLM), fun y => ?_, fun y => ?_,
    fun y η => ?_⟩
  · rw [abs_div, div_le_div_iff₀ (abs_pos.2 hbr0) hβ]
    have h1 := prim φ₁ c1 p1 m1 b1 y.re
    have h2 := prim φ₂ c2 p2 m2 b2 y.im
    have h3 := abs_sub (∫ v in (0 : ℝ)..y.re, φ₁ v) (∫ v in (0 : ℝ)..y.im, φ₂ v)
    have h4 := mul_le_mul_of_nonneg_right (h3.trans (add_le_add h1 h2)) hβ.le
    linarith
  · have h1 := (c1.integral_hasStrictDerivAt 0 y.re).hasDerivAt.comp_hasFDerivAt y Complex.reCLM.hasFDerivAt
    have h2 := (c2.integral_hasStrictDerivAt 0 y.im).hasDerivAt.comp_hasFDerivAt y Complex.imCLM.hasFDerivAt
    have h3 := (h1.sub h2).const_smul (β.re)⁻¹
    refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)
    simp [div_eq_inv_mul]
  · rw [(hS y).tsum_eq]
    have e : (((φ₁ y.re : ℂ) + (φ₂ y.im : ℂ) * I) * (starRingEnd ℂ) η).re
        + ((β.re)⁻¹ • (φ₁ y.re • Complex.reCLM - φ₂ y.im • Complex.imCLM)) (-(β * (starRingEnd ℂ) η))
        = -(β.im / β.re) * (φ₁ y.re * η.im - φ₂ y.im * η.re) := by
      simp [Complex.mul_re, Complex.mul_im]
      field_simp
      ring
    rw [e, abs_mul, abs_neg, abs_div]
    have h1 : |β.im| / |β.re| ≤ 2 * σ ^ 2 := by
      rw [div_le_iff₀ (abs_pos.2 hbr0)]
      have := mul_le_mul_of_nonneg_left hbr (show 0 ≤ 2 * σ ^ 2 by positivity)
      linarith
    have h2 : |φ₁ y.re * η.im - φ₂ y.im * η.re| ≤ 2 * ‖η‖ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      have a := mul_le_mul (b1 y.re) (Complex.abs_im_le_norm η) (abs_nonneg _) zero_le_one
      have b := mul_le_mul (b2 y.im) (Complex.abs_re_le_norm η) (abs_nonneg _) zero_le_one
      linarith
    refine (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq ?_
    ring

theorem e3_lip_holds : e3_lip := by
  intro Cw Ct Cu CU K
  set C1 : ℝ := |Cu| * (1 + |Cw| * |Ct|) with hC1
  set C : ℝ := 2 * (|Cw| * |Ct|) * (C1 + 2 * |K|) + 4 with hC
  have hC10 : 0 ≤ C1 := by positivity
  have hC4 : 4 ≤ C := le_add_of_nonneg_left (by positivity)
  refine ⟨C, 1 / 2, by norm_num, fun σ hσ hσσ Pos A d s qc β z R h => ?_⟩
  have hσ1 : σ ≤ 1 := by linarith
  have hs : 0 < sval σ s := sval_pos hσ
  have hβ : 0 < ‖β‖ := lt_of_lt_of_le (pow_pos hσ 3) h.eps_lo
  obtain ⟨G, DG, hG, hDG, hGS⟩ := E3Abs.exists_G h hσ hσσ
  refine ⟨G, fun y => (hG y).trans (div_le_div_of_nonneg_right hC4 hβ.le), fun p X Y hX hY => ?_⟩
  set h0 : ℂ := Y - X with hh
  set Xs : ℝ → ℂ := fun r => X + (r : ℂ) * h0 with hXs
  set ys : ℝ → ℂ := fun r => d.yv qc β z R p (Xs r) with hys
  set η : ℂ := -(β * (starRingEnd ℂ) h0) with hη
  set M : ℂ → ℝ := fun y => ∑' a, d.w y a • d.U a p with hM
  set N : ℂ → ℂ := fun y => ∑' a, d.w y a • d.t a with hN
  -- the two series
  have hcU : ∀ y : ℂ, ∀ a, ‖d.U a p‖ ≤ |CU| * ‖qc‖ ^ 2 * (1 + ‖d.tw a - y‖) := by
    intro y a
    have h1 : |d.U a p| ≤ |CU| * ‖qc‖ ^ 2 :=
      (h.U_sup a p).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
    exact h1.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (norm_nonneg _)))
  have hty : ∀ y : ℂ, ∀ a, ‖d.t a - y‖ ≤ 2 * (1 + ‖d.tw a - y‖) := by
    intro y a
    have h1 := norm_sub_le_norm_sub_add_norm_sub (d.t a) (d.tw a) y
    linarith [h.near a, norm_nonneg (d.tw a - y)]
  have hct : ∀ y : ℂ, ∀ a, ‖d.t a‖ ≤ (2 + ‖y‖) * (1 + ‖d.tw a - y‖) := by
    intro y a
    have h1 := norm_le_norm_add_norm_sub' (d.t a) y
    have h2 := hty y a
    have h3 := mul_nonneg (norm_nonneg y) (norm_nonneg (d.tw a - y))
    nlinarith
  have sU := fun y => deriv_series h hσ y (fun a => d.U a p) (|CU| * ‖qc‖ ^ 2) (by positivity) (hcU y)
  have st := fun y => deriv_series h hσ y d.t (2 + ‖y‖) (by positivity) (hct y)
  have hwt : ∀ y : ℂ, HasSum (fun a => (d.w y a : ℂ) * (d.t a - y)) (N y - y) := by
    intro y
    have h1 := (st y).1.hasSum
    have h2 := (Complex.hasSum_ofReal.2 (h.w_sum y)).mul_right y
    rw [Complex.ofReal_one, one_mul] at h2
    have h3 := h1.sub h2
    simp only [Complex.real_smul, ← mul_sub] at h3
    simpa only [hN, Complex.real_smul] using h3
  have hFc : ∀ V : ℂ, d.Fc qc β z R G p V = M (d.yv qc β z R p V)
      + ((N (d.yv qc β z R p V) - d.yv qc β z R p V) * (starRingEnd ℂ) V).re + G (d.yv qc β z R p V)
      - (V * (starRingEnd ℂ) (β * (starRingEnd ℂ) V)).re / 2 := by
    intro V
    set y := d.yv qc β z R p V with hy
    have h1 : HasSum (fun a => d.w y a * d.U a p) (M y) := by
      simpa only [hM, smul_eq_mul] using (sU y).1.hasSum
    have h2 := Complex.hasSum_re ((hwt y).mul_right ((starRingEnd ℂ) V))
    have h3 : HasSum (fun a => d.w y a * (d.U a p + ((d.t a - y) * (starRingEnd ℂ) V).re))
        (M y + ((N y - y) * (starRingEnd ℂ) V).re) := by
      refine (h1.add h2).congr_fun fun a => ?_
      rw [mul_assoc, Complex.re_ofReal_mul]
      ring
    unfold TData.Fc
    rw [← hy, h3.tsum_eq]
  -- the derivative along the segment
  have hXd : ∀ r : ℝ, HasDerivAt Xs h0 r := by
    intro r
    have := ((hasDerivAt_id r).ofReal_comp.mul_const h0).const_add X
    simpa [hXs] using this
  have hcX : ∀ r : ℝ, HasDerivAt (fun r => (starRingEnd ℂ) (Xs r)) ((starRingEnd ℂ) h0) r := fun r =>
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r (hXd r)
  have hyd : ∀ r : ℝ, HasDerivAt ys η r := by
    intro r
    have := ((hcX r).const_mul β).const_sub (z + β * (starRingEnd ℂ) (R * d.pt p / qc))
    exact this
  set DM : ℝ → ℝ := fun r => ∑' a, fderiv ℝ (fun v => d.w v a) (ys r) η • d.U a p with hDM
  set DN : ℝ → ℂ := fun r => ∑' a, fderiv ℝ (fun v => d.w v a) (ys r) η • d.t a with hDN
  set g : ℝ → ℝ := fun r => M (ys r) + ((N (ys r) - ys r) * (starRingEnd ℂ) (Xs r)).re + G (ys r)
    - (Xs r * (starRingEnd ℂ) (β * (starRingEnd ℂ) (Xs r))).re / 2 with hg
  set g' : ℝ → ℝ := fun r => DM r + (DN r * (starRingEnd ℂ) (Xs r)).re
    + (((N (ys r) - ys r) * (starRingEnd ℂ) h0).re + DG (ys r) η) with hg'
  have hgd : ∀ r : ℝ, HasDerivAt g (g' r) r := by
    intro r
    have d1 : HasDerivAt (fun r => M (ys r)) (DM r) r := by
      have := (sU (ys r)).2.2.1.comp_hasDerivAt r (hyd r)
      rwa [deriv_apply (sU (ys r)).2.1] at this
    have d2 : HasDerivAt (fun r => N (ys r)) (DN r) r := by
      have := (st (ys r)).2.2.1.comp_hasDerivAt r (hyd r)
      rwa [deriv_apply (st (ys r)).2.1] at this
    have d3 : HasDerivAt (fun r => ((N (ys r) - ys r) * (starRingEnd ℂ) (Xs r)).re)
        ((DN r - η) * (starRingEnd ℂ) (Xs r) + (N (ys r) - ys r) * (starRingEnd ℂ) h0).re r :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt r ((d2.sub (hyd r)).mul (hcX r))
    have d4 : HasDerivAt (fun r => G (ys r)) (DG (ys r) η) r := (hDG (ys r)).comp_hasDerivAt r (hyd r)
    have d5 : HasDerivAt (fun r => (Xs r * (starRingEnd ℂ) (β * (starRingEnd ℂ) (Xs r))).re)
        (h0 * (starRingEnd ℂ) (β * (starRingEnd ℂ) (Xs r))
          + Xs r * (starRingEnd ℂ) (β * (starRingEnd ℂ) h0)).re r := by
      have h1 : HasDerivAt (fun r => (starRingEnd ℂ) (β * (starRingEnd ℂ) (Xs r)))
          ((starRingEnd ℂ) (β * (starRingEnd ℂ) h0)) r :=
        Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r ((hcX r).const_mul β)
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt r ((hXd r).mul h1)
    have d := ((d1.add d3).add d4).sub (d5.div_const 2)
    refine d.congr_deriv ?_
    have e : ((DN r - η) * (starRingEnd ℂ) (Xs r)).re
        - (h0 * (starRingEnd ℂ) (β * (starRingEnd ℂ) (Xs r)) + Xs r * (starRingEnd ℂ) (β * (starRingEnd ℂ) h0)).re / 2
        = (DN r * (starRingEnd ℂ) (Xs r)).re := by
      simp only [hη, map_mul, Complex.conj_conj, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.sub_re,
        Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
      ring
    simp only [Complex.add_re] at e ⊢
    simp only [hg', Complex.add_re]
    linarith
  have hbound : ∀ r ∈ Set.Ico (0 : ℝ) 1, ‖g' r‖ ≤ C * σ ^ 2 * ‖h0‖ := by
    intro r hr
    have hXr : ‖Xs r‖ ≤ |K| := by
      have e : Xs r = ((1 - r : ℝ) : ℂ) * X + (r : ℂ) * Y := by
        simp only [hXs, hh]
        push_cast
        ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg (by linarith [hr.2] : (0 : ℝ) ≤ 1 - r),
        Complex.norm_of_nonneg hr.1]
      have a := mul_le_mul_of_nonneg_left (hX.trans (le_abs_self K)) (by linarith [hr.2] : (0 : ℝ) ≤ 1 - r)
      have b := mul_le_mul_of_nonneg_left (hY.trans (le_abs_self K)) hr.1
      linarith
    have hηn : ‖η‖ = ‖β‖ * ‖h0‖ := by rw [hη, norm_neg, norm_mul, Complex.norm_conj]
    have hds : ‖η‖ / sval σ s ≤ 2 * σ ^ 2 * ‖h0‖ := by
      rw [div_le_iff₀ hs, hηn]
      have a := mul_le_mul_of_nonneg_right h.eps_hi (norm_nonneg h0)
      have b := mul_le_mul_of_nonneg_left (le_sval (s := s) hσ1)
        (show 0 ≤ 2 * σ ^ 2 * ‖h0‖ by positivity)
      nlinarith
    have hzero := deriv_one h hσ (ys r) η
    -- the current fields, after one value is subtracted
    have hDMb : |DM r| ≤ |Cw| * C1 * |Ct| / sval σ s * ‖η‖ := by
      have hUM : ∀ a, ‖d.U a p - M (ys r)‖ ≤ C1 * (1 + ‖d.tw a - ys r‖) := by
        intro a
        obtain ⟨hsum, hle⟩ := tails32 h (ys r)
        have hb : ∀ b, ‖d.w (ys r) b • (d.U a p - d.U b p)‖
            ≤ d.w (ys r) b * (|Cu| * (1 + ‖d.tw a - ys r‖))
              + |Cu| * |Cw| * (Wtail (1 / 32) (ys r) (d.tw b) * (1 + ‖d.tw b - ys r‖) ^ 2) := by
          intro b
          have hw := h.w_nonneg (ys r) b
          rw [norm_smul, Real.norm_of_nonneg hw, Real.norm_eq_abs]
          have h1 : |d.U a p - d.U b p| ≤ |Cu| * (1 + ‖d.tw a - ys r‖) + |Cu| * ‖d.tw b - ys r‖ := by
            refine (h.U_lip b a p |>.trans_eq rfl |> fun k => ?_)
            rw [abs_sub_comm] at k
            refine k.trans ((mul_le_mul_of_nonneg_right (le_abs_self _)
              (by positivity)).trans ?_)
            have := norm_sub_le_norm_sub_add_norm_sub (d.tw b) (ys r) (d.tw a)
            rw [norm_sub_rev (ys r)] at this
            have := mul_le_mul_of_nonneg_left this (abs_nonneg Cu)
            linarith
          have h2 : d.w (ys r) b * ‖d.tw b - ys r‖
              ≤ |Cw| * (Wtail (1 / 32) (ys r) (d.tw b) * (1 + ‖d.tw b - ys r‖) ^ 2) := by
            have h3 : ‖d.tw b - ys r‖ ≤ (1 + ‖d.tw b - ys r‖) ^ 2 := by
              nlinarith [norm_nonneg (d.tw b - ys r)]
            rw [← mul_assoc]
            exact mul_le_mul (w_le h hσ _ b).1 h3 (norm_nonneg _)
              (mul_nonneg (abs_nonneg _) (Wtail_nonneg _ _ _))
          have h4 := mul_le_mul_of_nonneg_left h1 hw
          have h5 := mul_le_mul_of_nonneg_left h2 (abs_nonneg Cu)
          linarith
        have hmaj := ((h.w_sum (ys r)).mul_right (|Cu| * (1 + ‖d.tw a - ys r‖))).add
          (hsum.hasSum.mul_left (|Cu| * |Cw|))
        have hdiff : HasSum (fun b => d.w (ys r) b • (d.U a p - d.U b p)) (d.U a p - M (ys r)) := by
          have h1 := (h.w_sum (ys r)).mul_right (d.U a p)
          rw [one_mul] at h1
          refine (h1.sub (sU (ys r)).1.hasSum).congr_fun fun b => ?_
          simp only [smul_eq_mul]
          ring
        rw [← hdiff.tsum_eq]
        refine (tsum_of_norm_bounded hmaj hb).trans ?_
        have h6 := mul_le_mul_of_nonneg_left hle (show 0 ≤ |Cu| * |Cw| by positivity)
        have h7 : 0 ≤ |Cu| * (|Cw| * |Ct|) * ‖d.tw a - ys r‖ := by positivity
        simp only [hC1]
        linarith
      obtain ⟨_, _, _, h4⟩ := deriv_series h hσ (ys r) (fun a => d.U a p - M (ys r)) C1 hC10 hUM
      have e : DM r = ∑' a, fderiv ℝ (fun v => d.w v a) (ys r) η • (d.U a p - M (ys r)) := by
        have h1 := (sU (ys r)).2.1.hasSum.mapL (ContinuousLinearMap.apply ℝ ℝ η)
        have h2 : HasSum (fun a => fderiv ℝ (fun v => d.w v a) (ys r) η • d.U a p) (DM r) := by
          have h3 : Summable (fun a => fderiv ℝ (fun v => d.w v a) (ys r) η • d.U a p) := by
            refine h1.summable.congr fun a => ?_
            simp
          exact h3.hasSum
        have h3 := h2.sub (hzero.mul_right (M (ys r)))
        rw [zero_mul, sub_zero] at h3
        rw [← h3.tsum_eq]
        refine tsum_congr fun a => ?_
        simp only [smul_eq_mul]
        ring
      rw [e, ← Real.norm_eq_abs]
      exact h4 η
    -- the ramp indices
    have hDNb : ‖DN r‖ ≤ |Cw| * 2 * |Ct| / sval σ s * ‖η‖ := by
      obtain ⟨_, _, _, h4⟩ := deriv_series h hσ (ys r) (fun a => d.t a - ys r) 2 zero_le_two (hty (ys r))
      have e : DN r = ∑' a, fderiv ℝ (fun v => d.w v a) (ys r) η • (d.t a - ys r) := by
        have h1 := (st (ys r)).2.1.hasSum.mapL (ContinuousLinearMap.apply ℝ ℂ η)
        have h2 : HasSum (fun a => fderiv ℝ (fun v => d.w v a) (ys r) η • d.t a) (DN r) := by
          have h3 : Summable (fun a => fderiv ℝ (fun v => d.w v a) (ys r) η • d.t a) := by
            refine h1.summable.congr fun a => ?_
            simp
          exact h3.hasSum
        have h3 := h2.sub (hzero.smul_const (ys r))
        rw [zero_smul, sub_zero] at h3
        rw [← h3.tsum_eq]
        exact tsum_congr fun a => (smul_sub _ _ _).symm
      rw [e]
      exact h4 η
    have hS := hGS (ys r) h0
    rw [(hwt (ys r)).tsum_eq, ← hη] at hS
    have hDNX : |(DN r * (starRingEnd ℂ) (Xs r)).re| ≤ ‖DN r‖ * |K| := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left hXr (norm_nonneg _)
    have t1 : |DM r| ≤ |Cw| * C1 * |Ct| * (2 * σ ^ 2 * ‖h0‖) := by
      refine hDMb.trans ?_
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hds (by positivity)
    have t2 : |(DN r * (starRingEnd ℂ) (Xs r)).re| ≤ |Cw| * 2 * |Ct| * (2 * σ ^ 2 * ‖h0‖) * |K| := by
      refine hDNX.trans (mul_le_mul_of_nonneg_right (hDNb.trans ?_) (abs_nonneg _))
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hds (by positivity)
    rw [Real.norm_eq_abs, hg']
    refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) hS)).trans_eq ?_
    rw [hC]
    ring
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := g) (f' := g') (C := C * σ ^ 2 * ‖h0‖)
    (fun r _ => (hgd r).hasDerivWithinAt) hbound
  have e1 : g 1 = d.Fc qc β z R G p Y := by
    have : Xs 1 = Y := by simp [hXs, hh]
    rw [hFc]
    simp only [hg, hys, this]
  have e0 : g 0 = d.Fc qc β z R G p X := by
    have : Xs 0 = X := by simp [hXs]
    rw [hFc]
    simp only [hg, hys, this]
  rw [e1, e0, Real.norm_eq_abs] at hmv
  exact hmv

namespace E3Abs

theorem toC_unit0 : toC (unitStep (0 : Fin 2)) = 1 := by
  apply Complex.ext <;> simp [toC, unitStep]

theorem toC_unit1 : toC (unitStep (1 : Fin 2)) = I := by
  apply Complex.ext <;> simp [toC, unitStep]

theorem Wtail_symm (γ : ℝ) (y t : ℂ) : Wtail γ y t = Wtail γ t y := by
  unfold Wtail
  rw [abs_sub_comm t.re, abs_sub_comm t.im]

/-- The tail weight changes by a bounded factor when one of the two points moves by at most one. -/
theorem Wtail_shift {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {y y0 : ℂ} (h : ‖y - y0‖ ≤ 1) (t : ℂ) :
    Wtail γ y t ≤ Real.exp 2 * Wtail γ y0 t := by
  unfold Wtail
  rw [← Real.exp_add, Real.exp_le_exp]
  have e1 : |y.re - y0.re| ≤ 1 := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans h
  have e2 : |y.im - y0.im| ≤ 1 := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans h
  have a := abs_sub_le t.re y.re y0.re
  have b := abs_sub_le t.im y.im y0.im
  have c : γ * (|t.re - y0.re| + |t.im - y0.im|) ≤ γ * (|t.re - y.re| + |t.im - y.im| + 2) :=
    mul_le_mul_of_nonneg_left (by linarith) h0
  linarith

end E3Abs

theorem e3_abstract_holds : e3_abstract := by
  intro Cw Ct Cu CU
  obtain ⟨Cc, σc, hσc, Hc⟩ := e3_contract_holds Cw Ct Cu CU
  obtain ⟨Cl, σl, hσl, Hl⟩ := e3_lip_holds Cw Ct Cu CU (|Cc| + 1)
  set E2 : ℝ := Real.exp 2 with hE2
  set K1 : ℝ := |Cl| * (2 * (4 * |Cw| * E2 ^ 2)) + |Cw| * E2 * (2 * (1 + |Cc|)) with hK1
  set K2 : ℝ := |Cw| * (|CU| + 2 * |Cc|) * |Ct| + |Cl| + |Cc| ^ 2 with hK2
  have hK10 : 0 ≤ K1 := by positivity
  have hK20 : 0 ≤ K2 := by positivity
  refine ⟨K1 + K2 + 16, min σc (min σl (1 / (2 * (1 + |Cc|)))), lt_min hσc (lt_min hσl (by positivity)),
    fun σ hσ hσσ Pos A d s qc β z R h => ?_⟩
  obtain ⟨X, hfix, hXb, hcon⟩ := Hc σ hσ (hσσ.trans (min_le_left _ _)) Pos A d s qc β z R h
  obtain ⟨G, hG, hLip⟩ := Hl σ hσ (hσσ.trans ((min_le_right _ _).trans (min_le_left _ _))) Pos A d s qc β z R h
  have hσC : σ * (2 * (1 + |Cc|)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 (hσσ.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hσ1 : σ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * (1 + |Cc|) by linarith [abs_nonneg Cc]) hσ.le
    linarith
  have hs : 0 < sval σ s := sval_pos hσ
  have hβ : 0 < ‖β‖ := lt_of_lt_of_le (pow_pos hσ 3) h.eps_lo
  have hq5 : 5 ≤ ‖qc‖ := h.q5
  have hq0 : 0 < ‖qc‖ := by linarith
  have hq2 : 1 ≤ ‖qc‖ ^ 2 := one_le_pow₀ (by linarith)
  have hσ3 : σ ^ 3 ≤ σ := by
    have := pow_le_pow_of_le_one hσ.le hσ1 (show 1 ≤ 3 by norm_num)
    rwa [pow_one] at this
  have hXc : ∀ p, ‖X p‖ ≤ |Cc| := fun p => (hXb p).trans (le_abs_self _)
  -- sums against the weights
  have hsm : ∀ (y : ℂ) (c : A → ℝ) (B : ℝ), 0 ≤ B → (∀ a, |c a| ≤ B * (1 + ‖d.tw a - y‖)) →
      Summable (fun a => d.w y a * c a) := by
    intro y c B hB hc
    simpa only [smul_eq_mul] using (deriv_series h hσ y c B hB (fun a => by simpa using hc a)).1
  have hty : ∀ (y : ℂ) (a : A), ‖d.t a - y‖ ≤ 2 + ‖d.tw a - y‖ := by
    intro y a
    have h1 := norm_sub_le_norm_sub_add_norm_sub (d.t a) (d.tw a) y
    linarith [h.near a]
  have hUb : ∀ a p, |d.U a p| ≤ |CU| * ‖qc‖ ^ 2 := fun a p =>
    (h.U_sup a p).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  have hfield : ∀ (y V : ℂ) (p : Pos) (a : A), |d.U a p + ((d.t a - y) * (starRingEnd ℂ) V).re|
      ≤ (|CU| * ‖qc‖ ^ 2 + 2 * ‖V‖) * (1 + ‖d.tw a - y‖) := by
    intro y V p a
    have h1 : |((d.t a - y) * (starRingEnd ℂ) V).re| ≤ (2 + ‖d.tw a - y‖) * ‖V‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (hty y a) (norm_nonneg _)
    refine (abs_add_le _ _).trans ((add_le_add (hUb a p) h1).trans ?_)
    have h2 : 0 ≤ |CU| * ‖qc‖ ^ 2 * ‖d.tw a - y‖ := by positivity
    have h3 : 0 ≤ ‖V‖ * ‖d.tw a - y‖ := by positivity
    linarith
  have hsF : ∀ (y V : ℂ) (p : Pos),
      Summable (fun a => d.w y a * (d.U a p + ((d.t a - y) * (starRingEnd ℂ) V).re)) := fun y V p =>
    hsm y _ _ (by positivity) (hfield y V p)
  refine ⟨fun p => d.Fc qc β z R G p (X p), fun p => ?_, fun xc p p' hp hp' z0 γ hγ => ?_⟩
  · show |d.Fc qc β z R G p (X p)| ≤ (K1 + K2 + 16) * ‖qc‖ ^ 2
    set y := d.yv qc β z R p (X p) with hy
    have h1 : |∑' a, d.w y a * (d.U a p + ((d.t a - y) * (starRingEnd ℂ) (X p)).re)|
        ≤ |Cw| * (|CU| + 2 * |Cc|) * |Ct| * ‖qc‖ ^ 2 := by
      obtain ⟨hsum, hle⟩ := tails32 h y
      set B : ℝ := (|CU| + 2 * |Cc|) * ‖qc‖ ^ 2 with hB
      have hb : ∀ a, ‖d.w y a * (d.U a p + ((d.t a - y) * (starRingEnd ℂ) (X p)).re)‖
          ≤ |Cw| * B * (Wtail (1 / 32) y (d.tw a) * (1 + ‖d.tw a - y‖) ^ 2) := by
        intro a
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.w_nonneg y a)]
        have h2 : |d.U a p + ((d.t a - y) * (starRingEnd ℂ) (X p)).re| ≤ B * (1 + ‖d.tw a - y‖) ^ 2 := by
          refine (hfield y (X p) p a).trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
          · have := mul_le_mul_of_nonneg_left hq2 (show 0 ≤ 2 * |Cc| by positivity)
            have := hXc p
            simp only [hB]
            linarith
          · exact le_self_pow₀ (le_add_of_nonneg_right (norm_nonneg _)) two_ne_zero
        refine (mul_le_mul (w_le h hσ y a).1 h2 (abs_nonneg _)
          (mul_nonneg (abs_nonneg _) (Wtail_nonneg _ _ _))).trans_eq ?_
        ring
      rw [← Real.norm_eq_abs]
      refine (tsum_of_norm_bounded (hsum.hasSum.mul_left (|Cw| * B)) hb).trans ?_
      refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_
      simp only [hB]
      ring
    have h2 : |G y| ≤ |Cl| * ‖qc‖ ^ 2 := by
      have hinv : ‖β‖⁻¹ ≤ ‖qc‖ := (inv_anti₀ (pow_pos hσ 3) h.eps_lo).trans h.qσ
      have h3 : ‖qc‖ ≤ ‖qc‖ ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
      refine (hG y).trans ?_
      rw [div_eq_mul_inv]
      exact mul_le_mul (le_abs_self _) (hinv.trans h3) (by positivity) (abs_nonneg _)
    have h3 : |(X p * (starRingEnd ℂ) (β * (starRingEnd ℂ) (X p))).re / 2| ≤ |Cc| ^ 2 * ‖qc‖ ^ 2 := by
      have h4 : |(X p * (starRingEnd ℂ) (β * (starRingEnd ℂ) (X p))).re| ≤ ‖β‖ * ‖X p‖ ^ 2 := by
        refine (Complex.abs_re_le_norm _).trans_eq ?_
        rw [norm_mul, Complex.norm_conj, norm_mul, Complex.norm_conj]
        ring
      have h5 : ‖β‖ ≤ 2 := by linarith [h.eps_hi]
      have h6 := mul_le_mul h5 (pow_le_pow_left₀ (norm_nonneg _) (hXc p) 2) (by positivity) zero_le_two
      have h7 := mul_le_mul_of_nonneg_left hq2 (sq_nonneg |Cc|)
      rw [abs_div, abs_two]
      linarith
    have e : d.Fc qc β z R G p (X p) = (∑' a, d.w y a * (d.U a p + ((d.t a - y) * (starRingEnd ℂ) (X p)).re))
        + G y - (X p * (starRingEnd ℂ) (β * (starRingEnd ℂ) (X p))).re / 2 := rfl
    rw [e]
    refine (abs_sub _ _).trans ?_
    refine (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3).trans ?_
    have h8 : K2 * ‖qc‖ ^ 2 ≤ (K1 + K2 + 16) * ‖qc‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    refine le_trans (le_of_eq ?_) h8
    simp only [hK2]
    ring
  · have hγ0 : 0 ≤ γ := by rcases hγ with e | ⟨e, _⟩ <;> norm_num [e]
    have hγ1 : γ ≤ 1 := by rcases hγ with e | ⟨e, _⟩ <;> norm_num [e]
    set hv : ℂ := R * (d.pt p' - d.pt p) / qc with hhv
    set ζ : ℂ := z + β * (starRingEnd ℂ) (R * xc / qc) with hζ
    set y := d.yv qc β z R p (X p) with hy
    set Z : A → ℝ := fun a => d.U a p' - d.U a p + ((d.t a - ζ) * (starRingEnd ℂ) hv).re with hZ
    show |d.Fc qc β z R G p' (X p') - d.Fc qc β z R G p (X p) - ∑' a, d.w ζ a * Z a|
      ≤ (K1 + K2 + 16) * (σ ^ 2 * (∑' a, Wtail γ ζ (d.tw a) * |Z a - z0|) + ‖β‖ / ‖qc‖ ^ 2)
    have hhn : ‖hv‖ ≤ 4 / ‖qc‖ := by
      rw [hhv, norm_div, norm_mul, h.Rn, one_mul]
      refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
      have h1 := norm_sub_le_norm_sub_add_norm_sub (d.pt p') xc (d.pt p)
      rw [norm_sub_rev xc] at h1
      linarith
    have hh1 : ‖hv‖ ≤ 1 := by
      refine hhn.trans ?_
      rw [div_le_one hq0]
      linarith
    have hyp' : d.yv qc β z R p' (X p + hv) = y := by
      rw [hy]
      unfold TData.yv
      rw [hhv]
      simp only [map_add, map_mul, map_div₀, map_sub]
      ring
    have hζy : ζ - y = β * (starRingEnd ℂ) (R * (xc - d.pt p) / qc) + β * (starRingEnd ℂ) (X p) := by
      rw [hζ, hy]
      unfold TData.yv
      simp only [map_mul, map_div₀, map_sub]
      ring
    have hxp : ‖R * (xc - d.pt p) / qc‖ ≤ 2 / ‖qc‖ := by
      rw [norm_div, norm_mul, h.Rn, one_mul, norm_sub_rev]
      exact div_le_div_of_nonneg_right hp (norm_nonneg _)
    have hyζ : ‖y - ζ‖ ≤ σ ^ 3 * (2 * (1 + |Cc|)) := by
      rw [norm_sub_rev, hζy, ← mul_add, norm_mul]
      have h1 : ‖(starRingEnd ℂ) (R * (xc - d.pt p) / qc) + (starRingEnd ℂ) (X p)‖ ≤ 1 + |Cc| := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [Complex.norm_conj]
          refine hxp.trans ?_
          rw [div_le_one hq0]
          linarith
        · rw [Complex.norm_conj]
          exact hXc p
      refine (mul_le_mul h.eps_hi h1 (norm_nonneg _) (by positivity)).trans_eq ?_
      ring
    have hyζ1 : ‖y - ζ‖ ≤ 1 :=
      hyζ.trans ((mul_le_mul_of_nonneg_right hσ3 (by positivity)).trans hσC)
    -- the tail sum on the right
    obtain ⟨hTs, _⟩ := h.tails γ hγ ζ
    set g : A → ℝ := fun a => Wtail γ ζ (d.tw a) * |Z a - z0| with hg
    have hg0 : ∀ a, 0 ≤ g a := fun a => mul_nonneg (Wtail_nonneg _ _ _) (abs_nonneg _)
    set M : ℝ := 2 * (|CU| * ‖qc‖ ^ 2) + 2 with hM
    have hZb : ∀ a, |Z a| ≤ M * (1 + ‖d.tw a - ζ‖) := by
      intro a
      have h1 : |((d.t a - ζ) * (starRingEnd ℂ) hv).re| ≤ 2 + ‖d.tw a - ζ‖ := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_conj]
        exact (mul_le_of_le_one_right (norm_nonneg _) hh1).trans (hty ζ a)
      have h2 := (abs_sub (d.U a p') (d.U a p)).trans (add_le_add (hUb a p') (hUb a p))
      refine (abs_add_le _ _).trans ((add_le_add h2 h1).trans ?_)
      have h3 : 0 ≤ (2 * (|CU| * ‖qc‖ ^ 2) + 1) * ‖d.tw a - ζ‖ := by positivity
      simp only [hM]
      linarith
    have hgs : Summable g := by
      refine Summable.of_nonneg_of_le hg0 (fun a => ?_) (hTs.mul_left (M + |z0|))
      have h1 : (1 : ℝ) ≤ 1 + ‖d.tw a - ζ‖ := le_add_of_nonneg_right (norm_nonneg _)
      have h2 : |Z a - z0| ≤ (M + |z0|) * (1 + ‖d.tw a - ζ‖) ^ 2 := by
        have h3 := (abs_sub (Z a) z0).trans (add_le_add (hZb a) (le_mul_of_one_le_right (abs_nonneg z0) h1))
        rw [← add_mul] at h3
        exact h3.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ h1 two_ne_zero) (by positivity))
      refine (mul_le_mul_of_nonneg_left h2 (Wtail_nonneg γ ζ (d.tw a))).trans_eq ?_
      ring
    set S : ℝ := ∑' a, g a with hS
    have hS0 : 0 ≤ S := tsum_nonneg hg0
    have hwγ : ∀ (v : ℂ) (a : A), d.w v a ≤ |Cw| * Wtail γ v (d.tw a) ∧
        ‖fderiv ℝ (fun u => d.w u a) v‖ ≤ |Cw| * Wtail γ v (d.tw a) / sval σ s := by
      intro v a
      have h1 := (h.w_tail γ hγ v a).trans
        (mul_le_mul_of_nonneg_right (le_abs_self Cw) (Wtail_nonneg _ _ _))
      have h2 : 0 ≤ sval σ s * ‖fderiv ℝ (fun u => d.w u a) v‖ := mul_nonneg hs.le (norm_nonneg _)
      have h3 := h.w_nonneg v a
      refine ⟨by linarith, ?_⟩
      rw [le_div_iff₀ hs]
      linarith
    have hwy : ∀ a, d.w y a ≤ |Cw| * E2 * Wtail γ ζ (d.tw a) := by
      intro a
      refine (hwγ y a).1.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (Wtail_shift hγ0 hγ1 hyζ1 _) (abs_nonneg _)
    -- the distance of `X p + h` from the solution at `p'`
    set v : A → ℂ := fun a => ((Z (d.nxt 0 a) - Z a : ℝ) : ℂ) + ((Z (d.nxt 1 a) - Z a : ℝ) : ℂ) * I with hvdef
    have hv_eq : ∀ a, v a = d.Bc a p' - d.Bc a p + hv := by
      intro a
      have e0 : Z (d.nxt 0 a) - Z a
          = (d.U (d.nxt 0 a) p' - d.U a p') - (d.U (d.nxt 0 a) p - d.U a p) + hv.re := by
        have : d.t (d.nxt 0 a) - ζ = (d.t a - ζ) + 1 := by
          rw [h.t_nxt, toC_unit0]
          ring
        simp only [hZ, this, add_mul, one_mul, Complex.add_re, Complex.conj_re]
        ring
      have e1 : Z (d.nxt 1 a) - Z a
          = (d.U (d.nxt 1 a) p' - d.U a p') - (d.U (d.nxt 1 a) p - d.U a p) + hv.im := by
        have : d.t (d.nxt 1 a) - ζ = (d.t a - ζ) + I := by
          rw [h.t_nxt, toC_unit1]
          ring
        have eI : (I * (starRingEnd ℂ) hv).re = hv.im := by simp
        simp only [hZ, this, add_mul, Complex.add_re, eI]
        ring
      simp only [hvdef]
      rw [e0, e1]
      unfold TData.Bc
      conv_rhs => rw [← Complex.re_add_im hv]
      push_cast
      ring
    have hsB : ∀ q, HasSum (fun a => (d.w y a : ℂ) * d.Bc a q) (∑' a, (d.w y a : ℂ) * d.Bc a q) := by
      intro q
      have := (deriv_series h hσ y (fun a => d.Bc a q) (4 * |Cu|) (by positivity) fun a =>
        (norm_Bc h a q).trans (le_mul_of_one_le_right (by positivity)
          (le_add_of_nonneg_right (norm_nonneg _)))).1
      simpa only [Complex.real_smul] using this.hasSum
    have hres : HasSum (fun a => (d.w y a : ℂ) * v a) (X p + hv - d.Phi qc β z R p' (X p + hv)) := by
      have h1 : HasSum (fun a => (d.w y a : ℂ) * hv) hv := by
        have := (Complex.hasSum_ofReal.2 (h.w_sum y)).mul_right hv
        rwa [Complex.ofReal_one, one_mul] at this
      have h2 := ((hsB p').sub (hsB p)).add h1
      have e : X p + hv - d.Phi qc β z R p' (X p + hv)
          = (∑' a, (d.w y a : ℂ) * d.Bc a p') - (∑' a, (d.w y a : ℂ) * d.Bc a p) + hv := by
        have h3 : X p = -∑' a, (d.w y a : ℂ) * d.Bc a p := hfix p
        have h4 : d.Phi qc β z R p' (X p + hv) = -∑' a, (d.w y a : ℂ) * d.Bc a p' := by
          unfold TData.Phi
          rw [hyp']
        rw [h4]
        linear_combination h3
      rw [e]
      refine h2.congr_fun fun a => ?_
      rw [hv_eq]
      ring
    have hresb : ‖X p + hv - d.Phi qc β z R p' (X p + hv)‖ ≤ 4 * |Cw| * E2 ^ 2 * S := by
      have hb : ∀ a, ‖(d.w y a : ℂ) * v a‖
          ≤ |Cw| * E2 ^ 2 * (g (d.nxt 0 a) + g (d.nxt 1 a) + 2 * g a) := by
        intro a
        have hw := h.w_nonneg y a
        rw [norm_mul, Complex.norm_of_nonneg hw]
        have h1 : ‖v a‖ ≤ |Z (d.nxt 0 a) - z0| + |Z (d.nxt 1 a) - z0| + 2 * |Z a - z0| := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs]
          have a0 := abs_sub_le (Z (d.nxt 0 a)) z0 (Z a)
          have a1 := abs_sub_le (Z (d.nxt 1 a)) z0 (Z a)
          rw [abs_sub_comm z0] at a0 a1
          linarith
        have hE1 : 1 ≤ E2 := Real.one_le_exp zero_le_two
        have hn : ∀ j, d.w y a * |Z (d.nxt j a) - z0| ≤ |Cw| * E2 ^ 2 * g (d.nxt j a) := by
          intro j
          have h2 : Wtail γ ζ (d.tw a) ≤ E2 * Wtail γ ζ (d.tw (d.nxt j a)) := by
            rw [Wtail_symm γ ζ, Wtail_symm γ ζ (d.tw (d.nxt j a))]
            refine Wtail_shift hγ0 hγ1 ?_ _
            rw [h.tw_nxt, sub_add_cancel_left, norm_neg, norm_toC_unitStep]
          have h3 := (hwy a).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
          refine (mul_le_mul_of_nonneg_right h3 (abs_nonneg _)).trans_eq ?_
          simp only [hg]
          ring
        have h0 : d.w y a * |Z a - z0| ≤ |Cw| * E2 ^ 2 * g a := by
          refine (mul_le_mul_of_nonneg_right (hwy a) (abs_nonneg _)).trans ?_
          have h2 : |Cw| * E2 ≤ |Cw| * E2 ^ 2 :=
            mul_le_mul_of_nonneg_left (le_self_pow₀ hE1 two_ne_zero) (abs_nonneg _)
          have h3 := mul_le_mul_of_nonneg_right h2 (hg0 a)
          refine le_trans (le_of_eq ?_) h3
          simp only [hg]
          ring
        refine (mul_le_mul_of_nonneg_left h1 hw).trans ?_
        have := hn 0
        have := hn 1
        linarith
      have hsn : ∀ j, Summable (fun a => g (d.nxt j a)) := fun j => hgs.comp_injective (h.nxt_inj j)
      have hln : ∀ j, ∑' a, g (d.nxt j a) ≤ S := fun j =>
        tsum_comp_le_tsum_of_inj hgs hg0 (h.nxt_inj j)
      have hmaj := (((hsn 0).hasSum.add (hsn 1).hasSum).add (hgs.hasSum.mul_left 2)).mul_left (|Cw| * E2 ^ 2)
      rw [← hres.tsum_eq]
      refine (tsum_of_norm_bounded hmaj hb).trans ?_
      have h1 := hln 0
      have h2 := hln 1
      rw [← hS]
      refine (mul_le_mul_of_nonneg_left (show _ ≤ 4 * S by linarith) (by positivity)).trans_eq ?_
      ring
    -- the difference in `X`
    have h1 : |d.Fc qc β z R G p' (X p') - d.Fc qc β z R G p' (X p + hv)|
        ≤ |Cl| * (2 * (4 * |Cw| * E2 ^ 2)) * (σ ^ 2 * S) := by
      have hXh : ‖X p + hv‖ ≤ |Cc| + 1 := (norm_add_le _ _).trans (add_le_add (hXc p) hh1)
      have hX' : ‖X p'‖ ≤ |Cc| + 1 := (hXc p').trans (by linarith)
      refine (hLip p' (X p + hv) (X p') hXh hX').trans ?_
      have h2 : ‖X p' - (X p + hv)‖ ≤ 2 * (4 * |Cw| * E2 ^ 2 * S) := by
        rw [norm_sub_rev]
        exact (hcon p' (X p + hv)).trans (mul_le_mul_of_nonneg_left hresb zero_le_two)
      refine (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self Cl) (sq_nonneg σ)) h2 (norm_nonneg _)
        (by positivity)).trans_eq ?_
      ring
    -- the change of the weights
    have hsZ : ∀ u : ℂ, ‖u - ζ‖ ≤ 1 → Summable (fun a => d.w u a * Z a) := by
      intro u hu
      refine hsm u Z (M * 2) (by positivity) fun a => (hZb a).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h2 := norm_sub_le_norm_sub_add_norm_sub (d.tw a) u ζ
      linarith [norm_nonneg (d.tw a - u)]
    have hsy := hsZ y hyζ1
    have hsζ := hsZ ζ (by simp)
    have h2 : |(∑' a, d.w y a * Z a) - ∑' a, d.w ζ a * Z a| ≤ |Cw| * E2 * (2 * (1 + |Cc|)) * (σ ^ 2 * S) := by
      have hdiff : HasSum (fun a => (d.w y a - d.w ζ a) * (Z a - z0))
          ((∑' a, d.w y a * Z a) - ∑' a, d.w ζ a * Z a) := by
        have h3 := ((h.w_sum y).sub (h.w_sum ζ)).mul_right z0
        have h4 := (hsy.hasSum.sub hsζ.hasSum).sub h3
        rw [sub_self, zero_mul, sub_zero] at h4
        refine h4.congr_fun fun a => ?_
        ring
      set D : ℝ := |Cw| * E2 * (‖y - ζ‖ / sval σ s) with hD
      have hb : ∀ a, ‖(d.w y a - d.w ζ a) * (Z a - z0)‖ ≤ D * g a := by
        intro a
        rw [norm_mul, Real.norm_eq_abs (Z a - z0)]
        have h3 : ‖d.w y a - d.w ζ a‖ ≤ |Cw| * E2 * Wtail γ ζ (d.tw a) / sval σ s * ‖y - ζ‖ := by
          refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun u => d.w u a)
            (s := Metric.closedBall ζ 1) (fun u _ => h.w_diff u a) (fun u hu => ?_) (convex_closedBall ζ 1)
            (Metric.mem_closedBall_self zero_le_one) (by rwa [Metric.mem_closedBall, dist_eq_norm])
          rw [Metric.mem_closedBall, dist_eq_norm] at hu
          refine (hwγ u a).2.trans (div_le_div_of_nonneg_right ?_ hs.le)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (Wtail_shift hγ0 hγ1 hu _) (abs_nonneg _)
        refine (mul_le_mul_of_nonneg_right h3 (abs_nonneg _)).trans_eq ?_
        simp only [hD, hg]
        ring
      have h3 : ‖y - ζ‖ / sval σ s ≤ 2 * (1 + |Cc|) * σ ^ 2 := by
        rw [div_le_iff₀ hs]
        have h4 := mul_le_mul_of_nonneg_left (le_sval (s := s) hσ1)
          (show 0 ≤ 2 * (1 + |Cc|) * σ ^ 2 by positivity)
        refine hyζ.trans (le_trans (le_of_eq ?_) h4)
        ring
      rw [← hdiff.tsum_eq, ← Real.norm_eq_abs]
      refine (tsum_of_norm_bounded (hgs.hasSum.mul_left D) hb).trans ?_
      rw [← hS]
      have h4 : D ≤ |Cw| * E2 * (2 * (1 + |Cc|) * σ ^ 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
      refine (mul_le_mul_of_nonneg_right h4 hS0).trans_eq ?_
      ring
    -- the two terms of second order
    set r : ℝ := (β * (starRingEnd ℂ) (R * (xc - d.pt p) / qc) * (starRingEnd ℂ) hv).re
      - (hv * (starRingEnd ℂ) (β * (starRingEnd ℂ) hv)).re / 2 with hr
    have h3 : |r| ≤ 16 * (‖β‖ / ‖qc‖ ^ 2) := by
      have a1 : |(β * (starRingEnd ℂ) (R * (xc - d.pt p) / qc) * (starRingEnd ℂ) hv).re|
          ≤ ‖β‖ * (2 / ‖qc‖) * (4 / ‖qc‖) := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hxp (norm_nonneg _)) hhn (norm_nonneg _) (by positivity)
      have a2 : |(hv * (starRingEnd ℂ) (β * (starRingEnd ℂ) hv)).re| ≤ 4 / ‖qc‖ * (‖β‖ * (4 / ‖qc‖)) := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_conj, norm_mul, Complex.norm_conj]
        exact mul_le_mul hhn (mul_le_mul_of_nonneg_left hhn (norm_nonneg _)) (by positivity) (by positivity)
      have e : ‖β‖ * (2 / ‖qc‖) * (4 / ‖qc‖) + 4 / ‖qc‖ * (‖β‖ * (4 / ‖qc‖)) / 2 = 16 * (‖β‖ / ‖qc‖ ^ 2) := by
        ring
      rw [hr, ← e]
      refine (abs_sub _ _).trans (add_le_add a1 ?_)
      rw [abs_div, abs_two]
      exact div_le_div_of_nonneg_right a2 zero_le_two
    have h4 : d.Fc qc β z R G p' (X p + hv) - d.Fc qc β z R G p (X p) = (∑' a, d.w y a * Z a) + r := by
      have F' : d.Fc qc β z R G p' (X p + hv)
          = (∑' a, d.w y a * (d.U a p' + ((d.t a - y) * (starRingEnd ℂ) (X p + hv)).re)) + G y
            - ((X p + hv) * (starRingEnd ℂ) (β * (starRingEnd ℂ) (X p + hv))).re / 2 := by
        unfold TData.Fc
        rw [hyp']
      have F : d.Fc qc β z R G p (X p)
          = (∑' a, d.w y a * (d.U a p + ((d.t a - y) * (starRingEnd ℂ) (X p)).re)) + G y
            - (X p * (starRingEnd ℂ) (β * (starRingEnd ℂ) (X p))).re / 2 := rfl
      have hsum : (∑' a, d.w y a * (d.U a p' + ((d.t a - y) * (starRingEnd ℂ) (X p + hv)).re))
          - (∑' a, d.w y a * (d.U a p + ((d.t a - y) * (starRingEnd ℂ) (X p)).re))
          = (∑' a, d.w y a * Z a) + ((ζ - y) * (starRingEnd ℂ) hv).re := by
        have a1 := (hsF y (X p + hv) p').hasSum.sub (hsF y (X p) p).hasSum
        have a2 := hsy.hasSum.add ((h.w_sum y).mul_right ((ζ - y) * (starRingEnd ℂ) hv).re)
        rw [one_mul] at a2
        refine a1.unique (a2.congr_fun fun a => ?_)
        have e : (d.t a - y) * (starRingEnd ℂ) (X p + hv) = (d.t a - y) * (starRingEnd ℂ) (X p)
            + (d.t a - ζ) * (starRingEnd ℂ) hv + (ζ - y) * (starRingEnd ℂ) hv := by
          rw [map_add]
          ring
        rw [e]
        simp only [hZ, Complex.add_re]
        ring
      have hquad : ((X p + hv) * (starRingEnd ℂ) (β * (starRingEnd ℂ) (X p + hv))).re
          = (X p * (starRingEnd ℂ) (β * (starRingEnd ℂ) (X p))).re
            + 2 * (β * (starRingEnd ℂ) (X p) * (starRingEnd ℂ) hv).re
            + (hv * (starRingEnd ℂ) (β * (starRingEnd ℂ) hv)).re := by
        simp only [map_add, map_mul, Complex.conj_conj, Complex.mul_re, Complex.mul_im, Complex.add_re,
          Complex.add_im, Complex.conj_re, Complex.conj_im]
        ring
      have hcross : ((ζ - y) * (starRingEnd ℂ) hv).re
          = (β * (starRingEnd ℂ) (R * (xc - d.pt p) / qc) * (starRingEnd ℂ) hv).re
            + (β * (starRingEnd ℂ) (X p) * (starRingEnd ℂ) hv).re := by
        rw [hζy, add_mul, Complex.add_re]
      rw [F', F, hr, hquad]
      linear_combination hsum + hcross
    have e : d.Fc qc β z R G p' (X p') - d.Fc qc β z R G p (X p) - ∑' a, d.w ζ a * Z a
        = (d.Fc qc β z R G p' (X p') - d.Fc qc β z R G p' (X p + hv))
          + ((∑' a, d.w y a * Z a) - ∑' a, d.w ζ a * Z a) + r := by
      linear_combination h4
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3).trans ?_)
    have hσS : 0 ≤ σ ^ 2 * S := mul_nonneg (sq_nonneg _) hS0
    have herr : 0 ≤ ‖β‖ / ‖qc‖ ^ 2 := by positivity
    have a1 : K1 * (σ ^ 2 * S) ≤ (K1 + K2 + 16) * (σ ^ 2 * S) := mul_le_mul_of_nonneg_right (by linarith) hσS
    have a2 : 16 * (‖β‖ / ‖qc‖ ^ 2) ≤ (K1 + K2 + 16) * (‖β‖ / ‖qc‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) herr
    rw [mul_add (K1 + K2 + 16)]
    refine le_trans (le_of_eq ?_) (add_le_add a1 a2)
    simp only [hK1]
    ring

end FinalRotors

#print axioms FinalRotors.e3_contract_holds
#print axioms FinalRotors.e3_lip_holds
#print axioms FinalRotors.e3_abstract_holds
