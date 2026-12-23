import FourSectors.Statements

/-!
# The obstacle and the differences of the potential kernel

Both statements come from the planar asymptotics of the potential kernel with its constant, the decay of its unit
differences, and the Laplacian identity `Δ K = δ₀`.
-/

namespace AlignedRotor.FourSectors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor

namespace Obstacle

theorem norm_toC (x : Z2) : ‖toC x‖ = zdNorm x := by
  have h1 : ‖toC x‖ ^ 2 = zdNorm x ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, PotentialKernel.zdNorm_sq]
    show ((x 0 : ℤ) : ℝ) * ((x 0 : ℤ) : ℝ) + ((x 1 : ℤ) : ℝ) * ((x 1 : ℤ) : ℝ) = _
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 h1

theorem zdNorm_zero : zdNorm (0 : Z2) = 0 := by simp [zdNorm]

private theorem toC_add (x y : Z2) : toC (x + y) = toC x + toC y := by
  apply Complex.ext <;> simp [toC]

private theorem norm_toC_step (d : Fin 4) : ‖toC (step d)‖ = 1 := by
  have h : ‖toC (step d)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    fin_cases d <;> simp [toC, step]
  nlinarith [norm_nonneg (toC (step d))]

theorem zdNorm_step (d : Fin 4) : zdNorm (step d) = 1 := by rw [← norm_toC, norm_toC_step]

theorem zdNorm_add_step (x : Z2) (d : Fin 4) : zdNorm (x + step d) ≤ zdNorm x + 1 := by
  rw [← norm_toC, ← norm_toC, toC_add, ← norm_toC_step d]
  exact norm_add_le _ _

theorem zdNorm_sub_step (x : Z2) (d : Fin 4) : zdNorm x - 1 ≤ zdNorm (x + step d) := by
  have h := norm_le_add_norm_add (toC x) (toC (step d))
  rw [← toC_add, norm_toC, norm_toC, norm_toC_step] at h
  linarith

theorem sq_add_step (x : Z2) (d : Fin 4) :
    zdNorm (x + step d) ^ 2 = zdNorm x ^ 2 + 2 * Inner.inner ℝ (toC x) (toC (step d)) + 1 := by
  rw [← norm_toC, ← norm_toC, toC_add, norm_add_sq_real, norm_toC_step, one_pow]

/-- The asymptotics of the potential kernel, with its constant. -/
theorem kernel_asymp : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Z2, x ≠ 0 →
    |potentialKernel 2 x - (Real.log (zdNorm x) / (2 * Real.pi) + potentialKappa)| ≤ C / zdNorm x ^ 2 := by
  obtain ⟨C, h⟩ := BallGreens.green_asymp_two_all
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  have h1 := h x hx
  have hpos : 0 < zdNorm x := lt_of_lt_of_le one_pos (BallGreens.one_le_zdNorm hx)
  rw [BallGreens.zdGreen_two, Real.rpow_neg hpos.le, Real.rpow_two] at h1
  have e : potentialKernel 2 x - (Real.log (zdNorm x) / (2 * Real.pi) + potentialKappa)
      = -(-potentialKernel 2 x - (-(1 / (2 * Real.pi)) * Real.log (zdNorm x) - potentialKappa)) := by ring
  rw [e, abs_neg, div_eq_mul_inv (max C 0)]
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-- The logarithm of the norm, differenced once. -/
theorem log_diff (x : Z2) (d : Fin 4) (hx : 2 ≤ zdNorm x) :
    |Real.log (zdNorm (x + step d)) - Real.log (zdNorm x)
      - Inner.inner ℝ (toC x) (toC (step d)) / zdNorm x ^ 2| ≤ 19 / zdNorm x ^ 2 := by
  set s := zdNorm x with hs
  set a := Inner.inner ℝ (toC x) (toC (step d)) with ha
  have hs0 : 0 < s := by linarith
  have hw : s / 2 ≤ zdNorm (x + step d) := by
    have := zdNorm_sub_step x d
    linarith
  have hw0 : 0 < zdNorm (x + step d) := by linarith
  have hab : |a| ≤ s := by
    have h := abs_real_inner_le_norm (toC x) (toC (step d))
    rwa [norm_toC_step, mul_one, norm_toC] at h
  set t := (2 * a + 1) / s ^ 2 with ht
  have h1t : 1 + t = (zdNorm (x + step d) / s) ^ 2 := by
    rw [div_pow, sq_add_step, ← ha, ← hs, ht]
    field_simp
    ring
  have h14 : 1 / 4 ≤ 1 + t := by
    have h : 1 / 2 ≤ zdNorm (x + step d) / s := by
      rw [le_div_iff₀ hs0]
      linarith
    rw [h1t]
    nlinarith
  have htpos : 0 < 1 + t := by linarith
  have hlog : Real.log (zdNorm (x + step d)) - Real.log s = Real.log (1 + t) / 2 := by
    rw [h1t, Real.log_pow, Real.log_div hw0.ne' hs0.ne']
    push_cast
    ring
  have hup : Real.log (1 + t) - t ≤ 0 := by
    have := Real.log_le_sub_one_of_pos htpos
    linarith
  have hlow : -(4 * t ^ 2) ≤ Real.log (1 + t) - t := by
    have h := Real.one_sub_inv_le_log_of_pos htpos
    have e : 1 - (1 + t)⁻¹ = t - t ^ 2 / (1 + t) := by
      field_simp
      ring
    have h2 : t ^ 2 / (1 + t) ≤ 4 * t ^ 2 := by
      rw [div_le_iff₀ htpos]
      nlinarith [sq_nonneg t]
    linarith
  have htb : |t| ≤ 3 / s := by
    rw [ht, abs_div, abs_of_pos (pow_pos hs0 2), div_le_div_iff₀ (pow_pos hs0 2) hs0]
    have h : |2 * a + 1| ≤ 3 * s := by
      have := abs_le.1 hab
      rw [abs_le]
      constructor <;> linarith
    nlinarith
  have ht2 : t ^ 2 ≤ 9 / s ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg t) htb 2
    have e9 : (3 / s) ^ 2 = 9 / s ^ 2 := by
      rw [div_pow]
      norm_num
    rwa [sq_abs, e9] at h
  have e : Real.log (zdNorm (x + step d)) - Real.log s - a / s ^ 2
      = (Real.log (1 + t) - t) / 2 + 1 / 2 / s ^ 2 := by
    rw [hlog, ht]
    field_simp
    ring
  have h19 : (19 : ℝ) / s ^ 2 = 19 * (1 / s ^ 2) := by ring
  have h9 : (9 : ℝ) / s ^ 2 = 9 * (1 / s ^ 2) := by ring
  have h12 : (1 : ℝ) / 2 / s ^ 2 = 1 / 2 * (1 / s ^ 2) := by ring
  have hi : 0 ≤ 1 / s ^ 2 := by positivity
  rw [e, abs_le, h19, h12]
  rw [h9] at ht2
  constructor <;> linarith

end Obstacle

open Obstacle

theorem kernelDiff_holds : KernelDiff := by
  obtain ⟨C1, h1⟩ := kernelDifferences_holds 1 le_rfl
  obtain ⟨C2, h2⟩ := kernelDifferences_holds 2 one_le_two
  obtain ⟨Cg, hCg, hg⟩ := kernel_asymp
  set C := max (max C1 C2) (5 * Cg + 19) with hC
  have hC1 : C1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC2 : C2 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC3 : 5 * Cg + 19 ≤ C := le_max_right _ _
  refine ⟨C, by linarith, fun d x => ?_, fun d e x => ?_, fun d x hx => ?_⟩
  · have h := h1 [step d] rfl (by simp [zdNorm_step]) x
    rw [pow_one] at h
    exact h.trans (div_le_div_of_nonneg_right hC1 (add_nonneg zero_le_one (Real.sqrt_nonneg _)))
  · have h := h2 [step d, step e] rfl (by simp [zdNorm_step]) x
    exact h.trans (div_le_div_of_nonneg_right hC2 (sq_nonneg _))
  · have hs0 : 0 < zdNorm x := by linarith
    have hw : zdNorm x / 2 ≤ zdNorm (x + step d) := by
      have := zdNorm_sub_step x d
      linarith
    have hx0 : x ≠ 0 := by
      intro h
      rw [h, zdNorm_zero] at hx
      norm_num at hx
    have hy0 : x + step d ≠ 0 := by
      intro h
      rw [h, zdNorm_zero] at hw
      linarith
    have a := hg x hx0
    have b := hg (x + step d) hy0
    have b' : Cg / zdNorm (x + step d) ^ 2 ≤ 4 * Cg / zdNorm x ^ 2 := by
      have h := div_le_div_of_nonneg_left hCg (pow_pos (by linarith : 0 < zdNorm x / 2) 2)
        (pow_le_pow_left₀ (by linarith) hw 2)
      refine h.trans_eq ?_
      field_simp
      ring
    have l := log_diff x d hx
    have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    set s := zdNorm x with hs
    set ip := Inner.inner ℝ (toC x) (toC (step d)) with hip
    have l' : |(Real.log (zdNorm (x + step d)) - Real.log s - ip / s ^ 2) / (2 * Real.pi)| ≤ 19 / s ^ 2 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      exact (div_le_self (abs_nonneg _) hπ).trans l
    have e : latticeDiff (step d) (potentialKernel 2) x - ip / (2 * Real.pi * s ^ 2)
        = (potentialKernel 2 (x + step d) - (Real.log (zdNorm (x + step d)) / (2 * Real.pi) + potentialKappa))
          - (potentialKernel 2 x - (Real.log s / (2 * Real.pi) + potentialKappa))
          + (Real.log (zdNorm (x + step d)) - Real.log s - ip / s ^ 2) / (2 * Real.pi) := by
      unfold latticeDiff
      have := Real.pi_pos.ne'
      field_simp
      ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    have h5 : 4 * Cg / s ^ 2 + Cg / s ^ 2 + 19 / s ^ 2 = (5 * Cg + 19) / s ^ 2 := by ring
    refine le_trans ?_ (div_le_div_of_nonneg_right hC3 (sq_nonneg s))
    rw [← h5]
    exact add_le_add (add_le_add (b.trans b') a) l'

namespace Obstacle

/-- The radial profile is small within distance two inside the circle. -/
theorem prof_near {r s : ℝ} (hr : 4 ≤ r) (hs : r - 2 ≤ s) (hsr : s ≤ r) : |prof r s| ≤ 5 := by
  have hs0 : 0 < s := by linarith
  have hr0 : 0 < r := by linarith
  have hlow : 1 - s / r ≤ Real.log (r / s) := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hr0 hs0)
    rwa [inv_div] at h
  have hup : Real.log (r / s) ≤ r / s - 1 := Real.log_le_sub_one_of_pos (div_pos hr0 hs0)
  have h1 := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ r ^ 2 / 2)
  have h2 := mul_le_mul_of_nonneg_left hup (by positivity : 0 ≤ r ^ 2 / 2)
  have e1 : (s ^ 2 - r ^ 2) / 4 + r ^ 2 / 2 * (1 - s / r) = (r - s) ^ 2 / 4 := by
    field_simp
    ring
  have e2 : (s ^ 2 - r ^ 2) / 4 + r ^ 2 / 2 * (r / s - 1) = (r - s) ^ 2 / 4 + r * (r - s) ^ 2 / (2 * s) := by
    field_simp
    ring
  have ht : (r - s) ^ 2 ≤ 4 := by nlinarith
  have h3 : r * (r - s) ^ 2 / (2 * s) ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left ht hr0.le
    nlinarith
  have h4 := sq_nonneg (r - s)
  rw [prof, if_pos hsr, abs_le]
  constructor <;> linarith

theorem lap_sq (x : Z2) : ∑ d : Fin 4, (zdNorm (x + step d) ^ 2 - zdNorm x ^ 2) = 4 := by
  have h : ∀ y : Z2, zdNorm y ^ 2 = ((y 0 : ℤ) : ℝ) ^ 2 + ((y 1 : ℤ) : ℝ) ^ 2 := PotentialKernel.zdNorm_sq
  simp only [h, Fin.sum_univ_four]
  simp [step]
  ring

end Obstacle

theorem obstQ_holds : ObstQ := by
  obtain ⟨Cg, hCg, hg⟩ := kernel_asymp
  set M : ℝ := 9 * Real.pi * Cg + 5 with hM
  have hπ := Real.pi_pos
  have hM5 : 5 ≤ M := by
    have : 0 ≤ 9 * Real.pi * Cg := by positivity
    linarith
  refine ⟨8 * M + 1, 10, by linarith, fun G hr => ?_⟩
  have hr0 : 0 < G.r := by linarith
  have hn : (G.n : ℝ) = Real.pi * G.r ^ 2 := by
    rw [Agg.r, Real.sq_sqrt (by positivity)]
    field_simp
  -- the error of the obstacle against the profile, on `r/3 ≤ |x| ≤ r`
  have herr : ∀ x : Z2, G.r / 3 ≤ zdNorm x → zdNorm x ≤ G.r →
      |obstQ G x - prof G.r (zdNorm x)| ≤ 9 * Real.pi * Cg := by
    intro x h3 hle
    have hs0 : 0 < zdNorm x := by linarith
    have hx0 : x ≠ 0 := by
      intro h
      rw [h, zdNorm_zero] at hs0
      exact lt_irrefl _ hs0
    have e : obstQ G x - prof G.r (zdNorm x)
        = -((G.n : ℝ) * (potentialKernel 2 x - (Real.log (zdNorm x) / (2 * Real.pi) + potentialKappa))) := by
      rw [obstQ, prof, if_pos hle, if_pos hle, Real.log_div hr0.ne' hs0.ne', hn]
      field_simp
      ring
    rw [e, abs_neg, abs_mul, Nat.abs_cast]
    refine (mul_le_mul_of_nonneg_left (hg x hx0) (Nat.cast_nonneg _)).trans ?_
    rw [hn, mul_div_assoc', div_le_iff₀ (pow_pos hs0 2)]
    have h9 : G.r ^ 2 ≤ 9 * zdNorm x ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left h9 (mul_nonneg hπ.le hCg)
    nlinarith
  have hfar : ∀ x : Z2, G.r < zdNorm x → obstQ G x = 0 := fun x h => by
    rw [obstQ, if_neg (not_le.2 h)]
  have h1 : ∀ x, G.r / 3 ≤ zdNorm x → |obstQ G x - prof G.r (zdNorm x)| ≤ 9 * Real.pi * Cg := by
    intro x h3
    by_cases hle : zdNorm x ≤ G.r
    · exact herr x h3 hle
    · rw [hfar x (not_le.1 hle), prof, if_neg hle, sub_zero, abs_zero]
      positivity
  have h2 : ∀ x, |zdNorm x - G.r| ≤ 2 → |obstQ G x| ≤ M := by
    intro x h
    rw [abs_le] at h
    by_cases hle : zdNorm x ≤ G.r
    · have a := herr x (by linarith [h.1]) hle
      have b := prof_near (show 4 ≤ G.r by linarith) (show G.r - 2 ≤ zdNorm x by linarith [h.1]) hle
      have c := abs_sub_abs_le_abs_sub (obstQ G x) (prof G.r (zdNorm x))
      linarith
    · rw [hfar x (not_le.1 hle), abs_zero]
      linarith
  have h3 : ∀ x, zdNorm x < G.r - 1 → lap (obstQ G) x = 1 - (if x = 0 then (G.n : ℝ) else 0) := by
    intro x hx
    have hq : ∀ y : Z2, zdNorm y ≤ G.r → obstQ G y = (zdNorm y ^ 2 - G.r ^ 2) / 4
        - (G.n : ℝ) * (potentialKernel 2 y - potentialKappa - Real.log G.r / (2 * Real.pi)) := fun y h => by
      rw [obstQ, if_pos h]
    have hnb : ∀ d : Fin 4, obstQ G (x + step d) - obstQ G x
        = (zdNorm (x + step d) ^ 2 - zdNorm x ^ 2) / 4
          - (G.n : ℝ) * (potentialKernel 2 (x + step d) - potentialKernel 2 x) := by
      intro d
      have := zdNorm_add_step x d
      rw [hq _ (by linarith), hq x (by linarith)]
      ring
    have hK := Harmonic.lap_kernel x
    unfold lap at hK ⊢
    rw [Finset.sum_congr rfl fun d _ => hnb d, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum,
      lap_sq, hK]
    split <;> ring
  have h4 : ∀ x, G.r + 1 < zdNorm x → lap (obstQ G) x = 0 := by
    intro x hx
    refine Finset.sum_eq_zero fun d _ => ?_
    have := zdNorm_sub_step x d
    rw [hfar x (by linarith), hfar (x + step d) (by linarith), sub_zero]
  refine ⟨fun x h => (h1 x h).trans (by linarith), fun x h => (h2 x h).trans (by linarith), h3, h4, fun x hx => ?_⟩
  by_cases ha : zdNorm x < G.r - 1
  · rw [h3 x ha, if_neg hx, sub_zero, abs_one]
    linarith
  by_cases hb : G.r + 1 < zdNorm x
  · rw [h4 x hb, abs_zero]
    linarith
  have hb' := not_lt.1 hb
  have ha' := not_lt.1 ha
  have hx2 : |obstQ G x| ≤ M := h2 x (by rw [abs_le]; constructor <;> linarith)
  have hd : ∀ d : Fin 4, |obstQ G (x + step d) - obstQ G x| ≤ 2 * M := by
    intro d
    have u := zdNorm_add_step x d
    have l := zdNorm_sub_step x d
    have hy : |obstQ G (x + step d)| ≤ M := h2 _ (by rw [abs_le]; constructor <;> linarith)
    have := abs_sub (obstQ G (x + step d)) (obstQ G x)
    linarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun d _ => hd d).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

end AlignedRotor.FourSectors
