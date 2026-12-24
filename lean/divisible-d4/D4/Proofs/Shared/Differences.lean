-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
Symmetric second and fourth differences of a smooth function on `ℝ⁴`.
-/
import D4.Pieces.Evolution

open MeasureTheory ProbabilityTheory Filter
open LatticeProb LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology ContDiff

set_option maxSynthPendingDepth 5

namespace D4

lemma second_diff_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E4 → F}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (fderiv ℝ f)) {L : ℝ}
    (hL : ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ L) (z v : E4) :
    ‖f (z + v) + f (z - v) - (2 : ℝ) • f z‖ ≤ 2 * L * ‖v‖ ^ 2 := by
  have hL0 : 0 ≤ L :=
    le_trans (ContinuousLinearMap.opNorm_nonneg (fderiv ℝ (fderiv ℝ f) 0)) (hL 0)
  have hlip : ∀ w, ‖fderiv ℝ f w - fderiv ℝ f z‖ ≤ L * ‖w - z‖ := fun w =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hf' x) (fun x _ => hL x)
      (Set.mem_univ z) (Set.mem_univ w)
  have h1 : ∀ u : E4, ‖u‖ = ‖v‖ → ‖f (z + u) - f z - fderiv ℝ f z u‖ ≤ L * ‖v‖ ^ 2 := by
    intro u hu
    have h := (convex_closedBall z ‖v‖).norm_image_sub_le_of_norm_fderiv_le' (f := f)
      (𝕜 := ℝ) (φ := fderiv ℝ f z) (C := L * ‖v‖) (x := z) (y := z + u)
      (fun x _ => hf x) (fun x hx => (hlip x).trans
        (mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm]) hL0))
      (Metric.mem_closedBall_self (norm_nonneg _))
      (by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hu])
    rw [add_sub_cancel_left, hu] at h
    rw [pow_two, ← mul_assoc]
    exact h
  have h2 := h1 v rfl
  have h3 := h1 (-v) (norm_neg v)
  have e : f (z + v) + f (z - v) - (2 : ℝ) • f z
      = (f (z + v) - f z - fderiv ℝ f z v) + (f (z + -v) - f z - fderiv ℝ f z (-v)) := by
    rw [map_neg, ← sub_eq_add_neg, two_smul]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith

set_option maxHeartbeats 1000000 in
lemma fourth_diff_le {g : E4 → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) {L : ℝ}
    (hL : ∀ z, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) z‖ ≤ L) (z v : E4) :
    |g (z + v) + g (z - v) - 2 * g z - fderiv ℝ (fderiv ℝ g) z v v| ≤ 2 * L * ‖v‖ ^ 4 := by
  have hle : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := le_of_eq rfl
  have hne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) := hg.fderiv_right hle
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ g)) := h1.fderiv_right hle
  have h3 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) := h2.fderiv_right hle
  have hL0 : 0 ≤ L :=
    le_trans (ContinuousLinearMap.opNorm_nonneg (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) 0))
      (hL 0)
  set D := fderiv ℝ (fderiv ℝ g) with hD
  have hDsym : ∀ t : ℝ, ‖D (z + t • v) + D (z - t • v) - (2 : ℝ) • D z‖ ≤ 2 * L * ‖t • v‖ ^ 2 :=
    fun t => second_diff_le (h2.differentiable hne) (h3.differentiable hne) hL z (t • v)
  set f : ℝ → ℝ := fun t => g (z + t • v) + g (z - t • v) - 2 * g z - t ^ 2 * D z v v with hf
  set f1 : ℝ → ℝ := fun t =>
    fderiv ℝ g (z + t • v) v - fderiv ℝ g (z - t • v) v - 2 * t * D z v v with hf1
  set f2 : ℝ → ℝ := fun t => D (z + t • v) v v + D (z - t • v) v v - 2 * D z v v with hf2
  have hp : ∀ t : ℝ, HasDerivAt (fun τ : ℝ => z + τ • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add z
  have hm : ∀ t : ℝ, HasDerivAt (fun τ : ℝ => z - τ • v) (-v) t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_sub z
  have hd1 : ∀ t, HasDerivAt f (f1 t) t := by
    intro t
    have ha := (hg.differentiable hne (z + t • v)).hasFDerivAt.comp_hasDerivAt t (hp t)
    have hb := (hg.differentiable hne (z - t • v)).hasFDerivAt.comp_hasDerivAt t (hm t)
    have h := ((ha.add hb).sub_const (2 * g z)).sub ((hasDerivAt_pow 2 t).mul_const (D z v v))
    refine h.congr_deriv ?_
    simp only [hf1, map_neg]
    push_cast
    ring
  have hd2 : ∀ t, HasDerivAt f1 (f2 t) t := by
    intro t
    have ha := ((h1.differentiable hne (z + t • v)).hasFDerivAt.comp_hasDerivAt t (hp t)).clm_apply
      (hasDerivAt_const t v)
    have hb := ((h1.differentiable hne (z - t • v)).hasFDerivAt.comp_hasDerivAt t (hm t)).clm_apply
      (hasDerivAt_const t v)
    have h := (ha.sub hb).sub (((hasDerivAt_id t).const_mul 2).mul_const (D z v v))
    refine h.congr_deriv ?_
    simp only [hf2, hD, Function.comp_apply, map_zero, add_zero, map_neg,
      neg_apply]
    ring
  have hb2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f2 t‖ ≤ 2 * L * ‖v‖ ^ 4 := by
    intro t ht
    have e : f2 t = (D (z + t • v) + D (z - t • v) - (2 : ℝ) • D z) v v := by
      simp [hf2, two_smul, two_mul]
    rw [e]
    have htv : ‖t • v‖ ≤ ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    refine (ContinuousLinearMap.le_opNorm₂ _ v v).trans ?_
    have h := (hDsym t).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) htv 2) (by positivity))
    calc _ ≤ (2 * L * ‖v‖ ^ 2) * ‖v‖ * ‖v‖ := by gcongr
      _ = 2 * L * ‖v‖ ^ 4 := by ring
  have hf10 : f1 0 = 0 := by simp [hf1]
  have hf0 : f 0 = 0 := by
    simp only [hf, zero_smul, add_zero, sub_zero]
    ring
  have hb1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f1 t‖ ≤ 2 * L * ‖v‖ ^ 4 := by
    intro t ht
    have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hd2 x).hasDerivWithinAt) hb2 (Set.left_mem_Icc.2 zero_le_one) ht
    rw [hf10, sub_zero, sub_zero, Real.norm_of_nonneg ht.1] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) ht.2)
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd1 x).hasDerivWithinAt) hb1 (Set.left_mem_Icc.2 zero_le_one)
    (Set.right_mem_Icc.2 zero_le_one)
  rw [hf0, sub_zero, sub_zero, norm_one, mul_one] at h
  have e : f 1 = g (z + v) + g (z - v) - 2 * g z - D z v v := by
    simp [hf]
  rwa [e, Real.norm_eq_abs] at h

end D4
