-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
The killed walk lies below the walk and in the ball (l. 947).
-/
import DirectedSandpile.Defs

open MeasureTheory Filter Topology

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

private theorem killed_basic_ball (x0 : Site d) (ρ : ℝ) :
    {y : Site d | ‖toRd (y - x0)‖ ≤ ρ}.Finite := by
  refine Set.Finite.subset (Fintype.piFinset fun i =>
    Finset.Icc (x0 i - ⌈ρ⌉) (x0 i + ⌈ρ⌉)).finite_toSet fun y hy => ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  have h1 : ‖toRd (y - x0) i‖ ≤ ρ := (PiLp.norm_apply_le _ i).trans hy
  have h2 : |(((y i - x0 i : ℤ)) : ℝ)| ≤ (⌈ρ⌉ : ℝ) := by
    rw [← Real.norm_eq_abs]
    exact h1.trans (Int.le_ceil ρ)
  have h3 : |y i - x0 i| ≤ ⌈ρ⌉ := by exact_mod_cast h2
  rw [abs_le] at h3
  rw [Finset.mem_Icc]
  omega

private theorem killed_basic_le (x0 : Site d) (ρ : ℝ) (hρ : 0 ≤ ρ) (k : ℕ) :
    ∀ y : Site d, 0 ≤ killed d x0 ρ k y ∧ killed d x0 ρ k y ≤ walk d k (y - x0) ∧
      (killed d x0 ρ k y ≠ 0 → ‖toRd (y - x0)‖ ≤ ρ) := by
  induction k with
  | zero =>
    intro y
    simp only [killed, walk, sub_eq_zero]
    split_ifs with h
    · refine ⟨zero_le_one, le_rfl, fun _ => ?_⟩
      have : toRd (y - x0) = 0 := by
        rw [h, sub_self]
        ext i
        simp [toRd]
      rw [this, norm_zero]
      exact hρ
    · exact ⟨le_rfl, le_rfl, fun h0 => absurd rfl h0⟩
  | succ k ih =>
    intro y
    have hwalk : ∀ w : Site d, 0 ≤ walk d k w := fun w => by
      have h := ih (w + x0)
      rw [add_sub_cancel_right] at h
      exact h.1.trans h.2.1
    have hw0 : 0 ≤ nbr (walk d k) (y - x0) :=
      Finset.sum_nonneg fun i _ => add_nonneg (hwalk _) (hwalk _)
    have hk0 : 0 ≤ nbr (killed d x0 ρ k) y :=
      Finset.sum_nonneg fun i _ => add_nonneg (ih _).1 (ih _).1
    have hle : nbr (killed d x0 ρ k) y ≤ nbr (walk d k) (y - x0) := by
      refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_
      · rw [show y - x0 + unit i = y + unit i - x0 by abel]
        exact (ih _).2.1
      · rw [show y - x0 - unit i = y - unit i - x0 by abel]
        exact (ih _).2.1
    have hd : (0 : ℝ) < 2 * (d : ℝ) + 1 := by positivity
    simp only [killed, walk]
    split_ifs with h
    · exact ⟨div_nonneg (add_nonneg (ih y).1 hk0) hd.le,
        div_le_div_of_nonneg_right (add_le_add (ih y).2.1 hle) hd.le, fun _ => h⟩
    · exact ⟨le_rfl, div_nonneg (add_nonneg (hwalk _) hw0) hd.le, fun h0 => absurd rfl h0⟩

theorem killed_basic (x0 : Site d) (ρ : ℝ) (hρ : 0 ≤ ρ) (k : ℕ) (y : Site d) :
    0 ≤ killed d x0 ρ k y ∧ killed d x0 ρ k y ≤ walk d k (y - x0) ∧
      (killed d x0 ρ k y ≠ 0 → ‖toRd (y - x0)‖ ≤ ρ) ∧
      (Function.support (killed d x0 ρ k)).Finite := by
  obtain ⟨h1, h2, h3⟩ := killed_basic_le x0 ρ hρ k y
  exact ⟨h1, h2, h3, (killed_basic_ball x0 ρ).subset
    fun w hw => (killed_basic_le x0 ρ hρ k w).2.2 hw⟩

end DirectedSandpile
