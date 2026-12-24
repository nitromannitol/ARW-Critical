/-
Proves T_quadratic, T_quadP, T_quadQ.
-/
import DirectedSandpile.Defs

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

/-- The embedding of the lattice into `ℝ^d` is additive. -/
private theorem toRd_add (x y : Site d) : toRd (x + y) = toRd x + toRd y := by
  ext i
  simp [toRd]

/-- The embedding of the lattice into `ℝ^d` commutes with subtraction. -/
private theorem toRd_sub (x y : Site d) : toRd (x - y) = toRd x - toRd y := by
  ext i
  simp [toRd]

/-- A linear function has vanishing second difference along each lattice direction. -/
private theorem inner_pair (p : Rd d) (x : Site d) (i : Fin d) :
    inner ℝ p (toRd (x + unit i)) + inner ℝ p (toRd (x - unit i)) = 2 * inner ℝ p (toRd x) := by
  rw [toRd_add, toRd_sub, inner_add_right, inner_sub_right]
  ring

/-- The second difference of the quadratic form `x ↦ xᵀ M x` along the direction `e_i`
is `2 M i i`. -/
private theorem quad_pair (M : Matrix (Fin d) (Fin d) ℝ) (x : Site d) (i : Fin d) :
    (∑ j, ∑ k, ((x + unit i) j : ℝ) * M j k * ((x + unit i) k : ℝ)) +
      ∑ j, ∑ k, ((x - unit i) j : ℝ) * M j k * ((x - unit i) k : ℝ) =
      2 * ∑ j, ∑ k, (x j : ℝ) * M j k * (x k : ℝ) + 2 * M i i := by
  have hp : ∀ j, ((x + unit i) j : ℝ) = x j + if j = i then 1 else 0 := by
    intro j
    simp only [Pi.add_apply, LatticeProb.unit, Pi.single_apply]
    split_ifs <;> simp
  have hm : ∀ j, ((x - unit i) j : ℝ) = x j - if j = i then 1 else 0 := by
    intro j
    simp only [Pi.sub_apply, LatticeProb.unit, Pi.single_apply]
    split_ifs <;> simp
  have hE : ∑ j, ∑ k, (if j = i then (1 : ℝ) else 0) * M j k * (if k = i then 1 else 0) =
      M i i := by
    simp [ite_mul, mul_ite]
  simp only [hp, hm]
  rw [← hE]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Lemma quadratic: `T` maps a quadratic function `Q_{M,h}` plus an affine function of space to
the constant `tr M - (2d+1) h`. -/
theorem T_quadratic (M : SymMat d) (h : ℝ) (p : Rd d) (c : ℝ) (z : Pt d) :
    T (fun w => quadQ M h w + inner ℝ p (toRd w.2) + c) z =
      Matrix.trace M.1 - (2 * (d : ℝ) + 1) * h := by
  set f : Pt d → ℝ := fun w => quadQ M h w + inner ℝ p (toRd w.2) + c with hf
  have hpair : ∀ (t : ℤ) (x : Site d) (i : Fin d),
      f (t, x + unit i) + f (t, x - unit i) = 2 * f (t, x) + M.1 i i := by
    intro t x i
    have hq := quad_pair M.1 x i
    have hl := inner_pair p x i
    simp only [hf, quadQ]
    linear_combination (1 / 2 : ℝ) * hq + hl
  have htime : f (z.1 - 1, z.2) = f z - h := by
    simp only [hf, quadQ]
    push_cast
    ring
  have htr : Matrix.trace M.1 = ∑ i, M.1 i i := rfl
  simp only [T, nbr, hpair, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [htime, htr]
  ring

/-- `T P = 3d + 1` for `P(t, x) = |x|²/2 - t`. -/
theorem T_quadP (z : Pt d) : T (quadP (d := d)) z = 3 * (d : ℝ) + 1 := by
  have hfun : (quadP (d := d)) = fun w => quadQ (⟨1, Matrix.isSymm_one⟩ : SymMat d) (-1) w +
      inner ℝ (0 : Rd d) (toRd w.2) + 0 := by
    funext w
    have hrow : ∀ i, ∑ j, (w.2 i : ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ) i j * (w.2 j : ℝ) =
        (w.2 i : ℝ) ^ 2 := by
      intro i
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.one_apply_ne' hj]; ring)
        (fun hi => absurd (Finset.mem_univ i) hi), Matrix.one_apply_eq]
      ring
    simp only [quadP, quadQ, hrow, inner_zero_left, add_zero]
    ring
  rw [hfun, T_quadratic ⟨1, Matrix.isSymm_one⟩ (-1) 0 0 z]
  simp only [Matrix.trace_one, Fintype.card_fin]
  ring

/-- `T Q_{M,h} = tr M - (2d+1) h`. -/
theorem T_quadQ (M : SymMat d) (h : ℝ) (z : Pt d) :
    T (quadQ M h) z = Matrix.trace M.1 - (2 * (d : ℝ) + 1) * h := by
  simpa only [inner_zero_left, add_zero] using T_quadratic M h 0 0 z

end DirectedSandpile
