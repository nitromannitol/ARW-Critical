-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
eq. U-sign and eq. U-T (l. 917-926), for `U₁` and for `U₀`.
-/
import DirectedSandpile.Defs
import DirectedSandpile.NotBothDefs
import DirectedSandpile.Proofs.Quadratics

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

private theorem notBoth_U1_T_lin (a b c : Pt d → ℝ) (s : ℝ) (z : Pt d) :
    T (fun w => a w - b w - s * c w) z = T a z - T b z - s * T c z := by
  unfold T nbr
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private theorem notBoth_U1_T_cast (f : Pt d → ℤ) (z : Pt d) :
    T (fun w => (f w : ℝ)) z = ((T f z : ℤ) : ℝ) := by
  unfold T nbr
  push_cast
  ring

theorem notBoth_U1 (η f : Pt d → ℤ) (ηmin ηmax : ℤ) (hη : Bdd ηmin ηmax η) (M : SymMat d)
    (h s0 s1 : ℝ) (A : Finset (Pt d)) (hf : Subsol A η f) (z1 : Pt d) (_hz1 : z1 ∈ A)
    (q1 : Rd d) (l1 : ℝ)
    (hq : (q1, l1) ∈ slopeAt (fun z => (f z : ℝ) - quadQ M h z + s1 * quadP z) z1 A)
    (U : Pt d → ℝ) (hU : ∀ z, U z = inner ℝ q1 (toRd z.2) + l1 -
      ((f z : ℝ) - quadQ M h z + s1 * quadP z)) :
    U z1 ≤ 0 ∧ (∀ z' ∈ clos A, z'.1 < z1.1 → 0 ≤ U z') ∧
      ∀ z ∈ A, T U z ≤ Cnb d ηmin ηmax M h s0 s1 := by
  obtain ⟨hbefore, hat, _⟩ := hq
  dsimp only at hbefore hat
  refine ⟨by rw [hU]; linarith, fun z' hz' ht => ?_, fun z hz => ?_⟩
  · rw [hU]
    have := hbefore z' hz' ht
    linarith
  have hU' : U = fun w => (quadQ M h w + inner ℝ q1 (toRd w.2) + l1) - (f w : ℝ)
      - s1 * quadP w := by
    funext w; rw [hU]; ring
  have hT : T U z = Matrix.trace M.1 - (2 * (d : ℝ) + 1) * h - ((T f z : ℤ) : ℝ)
      - s1 * (3 * (d : ℝ) + 1) := by
    rw [hU', notBoth_U1_T_lin (fun w => quadQ M h w + inner ℝ q1 (toRd w.2) + l1)
      (fun w => (f w : ℝ)) quadP, T_quadratic, notBoth_U1_T_cast, T_quadP]
  have h1 : -(|(ηmax : ℝ)|) ≤ ((T f z : ℤ) : ℝ) := by
    have h2 : -ηmax ≤ T f z := by
      have := hf z hz
      have := (hη z).2
      omega
    have h3 : -(ηmax : ℝ) ≤ ((T f z : ℤ) : ℝ) := by exact_mod_cast h2
    exact (neg_le_neg (le_abs_self _)).trans h3
  have h4 : -(s1 * (3 * (d : ℝ) + 1)) ≤ (3 * (d : ℝ) + 1) * |s1| := by
    have := mul_le_mul_of_nonneg_left (neg_le_abs s1) (show (0 : ℝ) ≤ 3 * d + 1 by positivity)
    linarith
  have h5 : -((2 * (d : ℝ) + 1) * h) ≤ (2 * (d : ℝ) + 1) * |h| := by
    have := mul_le_mul_of_nonneg_left (neg_le_abs h) (show (0 : ℝ) ≤ 2 * d + 1 by positivity)
    linarith
  have h6 := le_abs_self (Matrix.trace M.1)
  have h7 : 0 ≤ (3 * (d : ℝ) + 1) * |s0| := by positivity
  have h8 := abs_nonneg (ηmin : ℝ)
  have h9 : (0 : ℝ) ≤ 2 * d := by positivity
  rw [hT]
  unfold Cnb
  rw [mul_add]
  linarith

theorem notBoth_U0 (η g : Pt d → ℤ) (ηmin ηmax : ℤ) (hη : Bdd ηmin ηmax η) (M : SymMat d)
    (h s0 s1 : ℝ) (A : Finset (Pt d)) (hg : Supersol A η g) (z0 : Pt d) (_hz0 : z0 ∈ A)
    (q0 : Rd d) (l0 : ℝ)
    (hq : (q0, l0) ∈ slopeAt (fun z => -((g z : ℝ) - quadQ M h z + s0 * quadP z)) z0 A)
    (U : Pt d → ℝ) (hU : ∀ z, U z = ((g z : ℝ) - quadQ M h z + s0 * quadP z) +
      (inner ℝ q0 (toRd z.2) + l0)) :
    U z0 ≤ 0 ∧ (∀ z' ∈ clos A, z'.1 < z0.1 → 0 ≤ U z') ∧
      ∀ z ∈ A, T U z ≤ Cnb d ηmin ηmax M h s0 s1 := by
  obtain ⟨hbefore, hat, _⟩ := hq
  dsimp only at hbefore hat
  refine ⟨by rw [hU]; linarith, fun z' hz' ht => ?_, fun z hz => ?_⟩
  · rw [hU]
    have := hbefore z' hz' ht
    linarith
  have hU' : U = fun w => (g w : ℝ) - (quadQ M h w + inner ℝ (-q0) (toRd w.2) + -l0)
      - (-s0) * quadP w := by
    funext w; rw [hU, inner_neg_left]; ring
  have hT : T U z = ((T g z : ℤ) : ℝ) - (Matrix.trace M.1 - (2 * (d : ℝ) + 1) * h)
      + s0 * (3 * (d : ℝ) + 1) := by
    rw [hU', notBoth_U1_T_lin (fun w => (g w : ℝ))
      (fun w => quadQ M h w + inner ℝ (-q0) (toRd w.2) + -l0) quadP, T_quadratic,
      notBoth_U1_T_cast, T_quadP]
    ring
  have h1 : ((T g z : ℤ) : ℝ) ≤ 2 * (d : ℝ) + |(ηmin : ℝ)| := by
    have h2 : T g z ≤ 2 * (d : ℤ) - ηmin := by
      have := hg z hz
      have := (hη z).1
      omega
    have h3 : ((T g z : ℤ) : ℝ) ≤ 2 * (d : ℝ) - (ηmin : ℝ) := by exact_mod_cast h2
    have := neg_le_abs (ηmin : ℝ)
    linarith
  have h4 : s0 * (3 * (d : ℝ) + 1) ≤ (3 * (d : ℝ) + 1) * |s0| := by
    have := mul_le_mul_of_nonneg_left (le_abs_self s0) (show (0 : ℝ) ≤ 3 * d + 1 by positivity)
    linarith
  have h5 : (2 * (d : ℝ) + 1) * h ≤ (2 * (d : ℝ) + 1) * |h| :=
    mul_le_mul_of_nonneg_left (le_abs_self h) (by positivity)
  have h6 := neg_le_abs (Matrix.trace M.1)
  have h7 : 0 ≤ (3 * (d : ℝ) + 1) * |s1| := by positivity
  have h8 := abs_nonneg (ηmax : ℝ)
  rw [hT]
  unfold Cnb
  rw [mul_add]
  linarith

end DirectedSandpile
