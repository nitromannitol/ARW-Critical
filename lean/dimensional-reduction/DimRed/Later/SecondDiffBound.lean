module

public import DimRed.Later.Pieces

@[expose] public section

/-! A second difference is bounded by the second derivative. -/

namespace DimRed.Later

open Set

theorem secondDiffBound_holds : SecondDiffBound := by
  intro f f' f'' B h1 h2 h3
  have mem : ∀ t ∈ Icc (-1 : ℝ) 1, |t| ≤ 1 := fun t ht => abs_le.2 ⟨ht.1, ht.2⟩
  have odd : ∀ t ∈ Icc (0 : ℝ) 1, |f' t - f' (-t)| ≤ 2 * B * t := by
    intro t ht
    have := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f') (f' := f'') (C := B)
      (fun x hx => (h2 x (mem x hx)).hasDerivWithinAt)
      (fun x hx => by rw [Real.norm_eq_abs]; exact h3 x (mem x hx))
      (x := -t) (y := t)
      ⟨by linarith [ht.2], by linarith [ht.1]⟩ ⟨by linarith [ht.1], ht.2⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_neg_eq_add,
      abs_of_nonneg (by linarith [ht.1] : 0 ≤ t + t)] at this
    linarith
  have mono : ∀ ε : ℝ, |ε| = 1 →
      0 ≤ B - ε * (f 1 + f (-1) - 2 * f 0) := by
    intro ε hε
    set φ : ℝ → ℝ := fun t => B * t ^ 2 - ε * (f t + f (-t) - 2 * f 0) with hφ
    have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (B * (2 * t) - ε * (f' t - f' (-t))) t := by
      intro t ht
      have a : |t| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], ht.2⟩
      have hn : HasDerivAt (fun x => f (-x)) (f' (-t) * -1) t :=
        (h1 (-t) (by rwa [abs_neg])).comp t (hasDerivAt_neg t)
      have := ((hasDerivAt_pow 2 t).const_mul B).sub
        ((((h1 t a).add hn).sub_const (2 * f 0)).const_mul ε)
      refine this.congr_deriv ?_
      push_cast; ring
    have hm : MonotoneOn φ (Icc 0 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
        (f' := fun t => B * (2 * t) - ε * (f' t - f' (-t)))
        (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hder t (interior_subset ht)).hasDerivWithinAt) (fun t ht => ?_)
      have ht' := interior_subset ht
      have : ε * (f' t - f' (-t)) ≤ 2 * B * t := by
        refine le_trans (le_abs_self _) ?_
        rw [abs_mul, hε, one_mul]
        exact odd t ht'
      linarith
    have := hm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
    have h0 : φ 0 = 0 := by simp only [hφ, neg_zero]; ring
    have h1' : φ 1 = B - ε * (f 1 + f (-1) - 2 * f 0) := by simp only [hφ]; ring
    rwa [h0, h1'] at this
  have p := mono 1 abs_one
  have m := mono (-1) (by rw [abs_neg, abs_one])
  rw [abs_le]
  constructor <;> linarith

end DimRed.Later
