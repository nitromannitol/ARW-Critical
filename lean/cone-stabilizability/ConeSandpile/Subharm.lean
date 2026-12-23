/-
The test function is subharmonic outside a finite set, and not much less on it.
-/
import ConeSandpile.Root

namespace ConeSandpile

namespace Subharm

private lemma taylor_two {s : ℝ} (hs : -1 < s) :
    1 - 2 * s + 3 * s ^ 2 - 4 * s ^ 3 ≤ 1 / (1 + s) ^ 2 := by
  have h1 : 0 < 1 + s := by linarith
  rw [le_div_iff₀ (by positivity)]
  have h : 0 ≤ s ^ 4 * (5 + 4 * s) := mul_nonneg (by positivity) (by linarith)
  nlinarith

private lemma taylor_three {s : ℝ} (hs : -1 < s) :
    1 - 3 * s + 6 * s ^ 2 - 10 * s ^ 3 ≤ 1 / (1 + s) ^ 3 := by
  have h1 : 0 < 1 + s := by linarith
  rw [le_div_iff₀ (by positivity)]
  have h : 0 ≤ s ^ 4 * (15 + 24 * s + 10 * s ^ 2) :=
    mul_nonneg (by positivity) (by nlinarith [sq_nonneg (s + 6 / 5)])
  nlinarith

/-- The lower bound for the weight at a neighbour, expanded at the centre. -/
private lemma weight_ge {N M : ℝ} (hN : 0 < N) (hM : 0 < M) :
    (1 - 2 * ((M - N) / N) + 3 * ((M - N) / N) ^ 2 - 4 * ((M - N) / N) ^ 3) / N ^ 2
        + 20 * ((1 - 3 * ((M - N) / N) + 6 * ((M - N) / N) ^ 2 - 10 * ((M - N) / N) ^ 3) / N ^ 3)
      ≤ 1 / M ^ 2 + 20 / M ^ 3 := by
  set s := (M - N) / N with hs
  have h1 : -1 < s := by
    rw [hs, lt_div_iff₀ hN]
    linarith
  have h2 : M = N * (1 + s) := by
    rw [hs]
    field_simp
    ring
  have h3 : 0 < 1 + s := by linarith
  have e2 : 1 / M ^ 2 = (1 / (1 + s) ^ 2) / N ^ 2 := by
    rw [h2]
    field_simp
  have e3 : 20 / M ^ 3 = 20 * ((1 / (1 + s) ^ 3) / N ^ 3) := by
    rw [h2]
    field_simp
  rw [e2, e3]
  gcongr
  · exact taylor_two h1
  · exact taylor_three h1

/-- The inequality for the four neighbours of a site far enough from the origin. -/
private lemma four {x y : ℝ} (hP : |x| + 1 ≤ y) (hN : 82 ≤ x ^ 2 + y ^ 2) :
    let P : ℝ → ℝ → ℝ := fun a b => b ^ 2 - a ^ 2
    let w : ℝ → ℝ → ℝ := fun a b => 1 / (a ^ 2 + b ^ 2) ^ 2 + 20 / (a ^ 2 + b ^ 2) ^ 3
    4 * (P x y * w x y) ≤ P (x + 1) y * w (x + 1) y + P (x - 1) y * w (x - 1) y
      + P x (y + 1) * w x (y + 1) + P x (y - 1) * w x (y - 1) := by
  intro P w
  have hx1 := le_abs_self x
  have hx2 := neg_abs_le x
  have hx0 := abs_nonneg x
  set N := x ^ 2 + y ^ 2 with hNdef
  have hN0 : 0 < N := by linarith
  have key : ∀ a b : ℝ, |a| ≤ b → 0 < a ^ 2 + b ^ 2 →
      let s := (a ^ 2 + b ^ 2 - N) / N
      P a b * ((1 - 2 * s + 3 * s ^ 2 - 4 * s ^ 3) / N ^ 2
          + 20 * ((1 - 3 * s + 6 * s ^ 2 - 10 * s ^ 3) / N ^ 3)) ≤ P a b * w a b := by
    intro a b hab hM s
    refine mul_le_mul_of_nonneg_left (weight_ge hN0 hM) ?_
    have := pow_le_pow_left₀ (abs_nonneg a) hab 2
    rw [sq_abs] at this
    exact sub_nonneg.2 this
  have hM : ∀ a b : ℝ, (a - x) ^ 2 + (b - y) ^ 2 = 1 → 0 < a ^ 2 + b ^ 2 := by
    intro a b h
    by_contra h0
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    rw [ha, hb] at h
    nlinarith
  have h1 := key (x + 1) y (abs_le.2 ⟨by linarith, by linarith⟩) (hM _ _ (by ring))
  have h2 := key (x - 1) y (abs_le.2 ⟨by linarith, by linarith⟩) (hM _ _ (by ring))
  have h3 := key x (y + 1) (abs_le.2 ⟨by linarith, by linarith⟩) (hM _ _ (by ring))
  have h4 := key x (y - 1) (abs_le.2 ⟨by linarith, by linarith⟩) (hM _ _ (by ring))
  refine le_trans ?_ (add_le_add (add_le_add (add_le_add h1 h2) h3) h4)
  have hP0 : 0 ≤ P x y := by
    have := pow_le_pow_left₀ hx0 (show |x| ≤ y by linarith) 2
    rw [sq_abs] at this
    exact sub_nonneg.2 this
  rw [← sub_nonneg]
  have hid : ∀ T : ℝ, T = P x y * (100 * N ^ 2 - 8048 * N - 10400) / N ^ 6 → 0 ≤ T := by
    intro T hT
    rw [hT]
    refine div_nonneg (mul_nonneg hP0 ?_) (by positivity)
    nlinarith
  refine hid _ ?_
  have hw : w x y = 1 / N ^ 2 + 20 / N ^ 3 := rfl
  rw [hw]
  simp only [P, hNdef]
  have hN' : x ^ 2 + y ^ 2 ≠ 0 := by
    rw [← hNdef]
    exact hN0.ne'
  field_simp
  ring

private lemma abs_lt_cast (z : Site) : |z.1| < z.2 ↔ |(z.1 : ℝ)| + 1 ≤ z.2 := by
  rw [← Int.add_one_le_iff]
  exact_mod_cast Iff.rfl

private lemma PP_nonneg {z : Site} (h : |(z.1 : ℝ)| ≤ z.2) : 0 ≤ PP z := by
  have := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at this
  exact sub_nonneg.2 this

private lemma GG_nonneg (c : ℝ) (z : Site) : 0 ≤ GG c z := by
  unfold GG
  split_ifs with h
  · exact mul_nonneg (PP_nonneg (by linarith [(abs_lt_cast z).1 h])) (le_max_right _ _)
  · exact le_rfl

/-- At a site of the closed cone, the test function is at least `P w - c P`. -/
private lemma GG_ge (c : ℝ) (z : Site) (h : |z.1| ≤ z.2) :
    PP z * (1 / NN z ^ 2 + 20 / NN z ^ 3) - c * PP z ≤ GG c z := by
  have h' : |(z.1 : ℝ)| ≤ z.2 := by exact_mod_cast h
  unfold GG
  split_ifs with hD
  · have h1 := mul_le_mul_of_nonneg_left
      (le_max_left (1 / NN z ^ 2 + 20 / NN z ^ 3 - c) 0) (PP_nonneg h')
    linarith
  · have h0 : |z.1| = z.2 := le_antisymm h (not_lt.1 hD)
    have h1 : PP z = 0 := by
      have h2 : |(z.1 : ℝ)| = z.2 := by exact_mod_cast h0
      unfold PP
      rw [← h2, sq_abs, sub_self]
    simp [h1]

end Subharm

open Subharm in
theorem subharmPiece : SubharmPiece := by
  intro c hc z
  have hnb : 0 ≤ GG c (z.1 + 1, z.2) + GG c (z.1 - 1, z.2) + GG c (z.1, z.2 + 1)
      + GG c (z.1, z.2 - 1) := by
    have h := GG_nonneg c
    exact add_nonneg (add_nonneg (add_nonneg (h _) (h _)) (h _)) (h _)
  have hlap : lap (GG c) z = GG c (z.1 + 1, z.2) + GG c (z.1 - 1, z.2) + GG c (z.1, z.2 + 1)
      + GG c (z.1, z.2 - 1) - 4 * GG c z := by
    unfold lap
    ring
  rw [hlap]
  by_cases hD : |z.1| < z.2
  swap
  · have h0 : GG c z = 0 := ite_eq_right hD
    have h1 : 0 ≤ (if z ∈ EE then hh z else 0) := by
      split_ifs with hE
      · exact absurd (Finset.mem_filter.1 hE).2.1 hD
      · exact le_rfl
    linarith
  have hD' := (abs_lt_cast z).1 hD
  have hP : 0 ≤ PP z := PP_nonneg (by linarith)
  have hG : GG c z = PP z * max (1 / NN z ^ 2 + 20 / NN z ^ 3 - c) 0 := ite_eq_left hD
  by_cases hE : z ∈ EE
  · rw [ite_eq_left hE]
    have h1 : GG c z ≤ hh z := by
      rw [hG, hh, ite_eq_left hD]
      have h2 : 0 ≤ 1 / NN z ^ 2 + 20 / NN z ^ 3 := by
        have : 0 ≤ NN z := add_nonneg (sq_nonneg _) (sq_nonneg _)
        positivity
      exact mul_le_mul_of_nonneg_left (max_le (by linarith) h2) hP
    linarith
  rw [ite_eq_right hE, mul_zero]
  rcases le_total (1 / NN z ^ 2 + 20 / NN z ^ 3 - c) 0 with hle | hle
  · rw [hG, max_eq_right hle]
    linarith
  have hN : (82 : ℝ) ≤ (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 := by
    have h1 : ¬ z.1 ^ 2 + z.2 ^ 2 ≤ 81 := by
      intro h81
      refine hE (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_Icc.2 ?_,
        Finset.mem_Icc.2 ?_⟩, hD, h81⟩)
      · constructor <;> nlinarith [sq_nonneg z.2]
      · exact ⟨le_trans (abs_nonneg _) hD.le, by nlinarith [sq_nonneg z.1]⟩
    exact_mod_cast (show (82 : ℤ) ≤ z.1 ^ 2 + z.2 ^ 2 by omega)
  have h := four hD' hN
  have hy : |z.1| + 1 ≤ z.2 := Int.add_one_le_iff.2 hD
  have ha := abs_le.1 (show |z.1| ≤ z.2 - 1 by omega)
  have g1 := GG_ge c (z.1 + 1, z.2) (abs_le.2 ⟨by omega, by omega⟩)
  have g2 := GG_ge c (z.1 - 1, z.2) (abs_le.2 ⟨by omega, by omega⟩)
  have g3 := GG_ge c (z.1, z.2 + 1) (abs_le.2 ⟨by omega, by omega⟩)
  have g4 := GG_ge c (z.1, z.2 - 1) (abs_le.2 ⟨by omega, by omega⟩)
  have harm : c * PP (z.1 + 1, z.2) + c * PP (z.1 - 1, z.2) + c * PP (z.1, z.2 + 1)
      + c * PP (z.1, z.2 - 1) = 4 * (c * PP z) := by
    simp only [PP, Int.cast_add, Int.cast_sub, Int.cast_one]
    ring
  have hz : GG c z = PP z * (1 / NN z ^ 2 + 20 / NN z ^ 3) - c * PP z := by
    rw [hG, max_eq_left hle]
    ring
  simp only [PP, NN, Int.cast_add, Int.cast_sub, Int.cast_one] at g1 g2 g3 g4 harm hz ⊢
  simp only at h
  linarith

end ConeSandpile
