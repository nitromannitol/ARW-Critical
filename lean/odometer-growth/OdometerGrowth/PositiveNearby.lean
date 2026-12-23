/-
Around a site with a value of order `n²`, a nonnegative function with bounded Laplacian has no
zero at distance `≤ α n`: at distance `r` from a zero it is at most `C r²` (library, quadratic
growth from the discrete Harnack inequality).
-/
import OdometerGrowth.Agreement
import RandomSandpile.Proofs.Sec5.HarnackQuadratic

noncomputable section

namespace OdometerGrowth

theorem positiveNearby : PositiveNearby := by
  intro d hd lam ε hε
  obtain ⟨C, hC⟩ := RandomSandpile.harnackQuadratic d hd (1 / 2) (by norm_num) (by norm_num) lam
  have hC1 : (0 : ℝ) < |C| + 1 := by positivity
  set α : ℝ := Real.sqrt (ε / (|C| + 1)) with hα
  have hα0 : 0 < α := Real.sqrt_pos.2 (div_pos hε hC1)
  refine ⟨α, hα0, fun n hn f hf hlap z hz y hyz => ?_⟩
  refine lt_of_le_of_ne (hf y) fun h0 => ?_
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have htoE : RandomSandpile.toE (z - y) = toE z - toE y := by
    ext i
    show (((z - y) i : ℤ) : ℝ) = ((z i : ℤ) : ℝ) - ((y i : ℤ) : ℝ)
    simp
  have hnorm : ‖RandomSandpile.toE (z - y)‖ ≤ α * n := by
    rw [htoE, norm_sub_rev]
    exact hyz
  -- translate the zero to the origin
  set g : Site d → ℝ := fun x => f (y + x) with hg
  have hglap : ∀ x, RandomSandpile.lapR g x = lapR f (y + x) := fun x => by
    rw [← lapR_eq]
    simp only [lapR, hg, add_assoc, add_sub_assoc]
  have hmem : z - y ∈ RandomSandpile.ballZ0
      (1 / 2 * (2 * ‖RandomSandpile.toE (z - y)‖ + 2)) := by
    have h00 : RandomSandpile.toE (0 : Site d) = 0 := by
      ext i
      show (((0 : Site d) i : ℤ) : ℝ) = 0
      simp
    show ‖RandomSandpile.toE (z - y) - RandomSandpile.toE 0‖ < _
    rw [h00, sub_zero]
    linarith
  have hbound := hC (2 * ‖RandomSandpile.toE (z - y)‖ + 2) g (fun x => hf _)
    (by simp [hg, ← h0]) (fun x _ => by rw [hglap]; exact hlap _) (z - y) hmem
  have hgz : g (z - y) = f z := by simp [hg]
  rw [hgz] at hbound
  have h1 : C * ‖RandomSandpile.toE (z - y)‖ ^ 2 ≤ |C| * (α * n) ^ 2 :=
    mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (sq_nonneg _)
      (abs_nonneg C)
  have h2 : |C| * (α * n) ^ 2 < ε * (n : ℝ) ^ 2 := by
    have hsq : α ^ 2 = ε / (|C| + 1) := by
      rw [hα, Real.sq_sqrt (div_pos hε hC1).le]
    have h3 : |C| * (ε / (|C| + 1)) < ε := by
      rw [← mul_div_assoc, div_lt_iff₀ hC1]
      nlinarith
    rw [mul_pow, hsq, ← mul_assoc]
    exact mul_lt_mul_of_pos_right h3 (pow_pos hn0 2)
  linarith

end OdometerGrowth

#print axioms OdometerGrowth.positiveNearby
