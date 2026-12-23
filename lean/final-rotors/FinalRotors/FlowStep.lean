/-
Symmetry in final rotors: on a simple cycle of nonzero winding the unit flow is one along every step
(`flowOnStep` of F.lean).
-/
import FinalRotors.F
import FinalRotors.X24e

namespace FinalRotors

namespace FlowStep

open AlignedRotor Complex

theorem toC_add (a b : Z2) : toC (a + b) = toC a + toC b := by
  apply Complex.ext <;> simp [toC]

theorem norm_toC_step (d : Fin 4) : ‖toC (step d)‖ = 1 := by
  fin_cases d <;> simp [toC, step, Complex.norm_def, Complex.normSq]

theorem one_le_norm_toC {h : Z2} (hh : h ≠ 0) : 1 ≤ ‖toC h‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hh
  have h1 : (1 : ℝ) ≤ |(h i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  refine h1.trans ?_
  fin_cases i
  · simpa [toC] using Complex.abs_re_le_norm (toC h)
  · simpa [toC] using Complex.abs_im_le_norm (toC h)

/-- A walk of `n` steps moves by at most `n`. -/
theorem norm_walk {q h : Z2} (c : TorusCycle q h) (n : ℕ) : ‖toC (c.x n) - toC (c.x 0)‖ ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [c.next, toC_add, add_sub_right_comm, Nat.cast_add_one]
    exact (norm_add_le _ _).trans (add_le_add ih (norm_toC_step _).le)

/-- A cycle of nonzero winding on a large torus has more than two steps. -/
theorem two_lt_len {q h : Z2} (hq : 5 ≤ ‖toC q‖) (hh : h ≠ 0) (c : TorusCycle q h) : 2 < c.len := by
  have h1 := norm_walk c c.len
  have h2 := c.winding 0
  rw [Nat.zero_add] at h2
  rw [h2, toC_add, add_sub_cancel_left, X24a.toC_mulG, norm_mul] at h1
  have h3 : (5 : ℝ) * 1 ≤ ‖toC q‖ * ‖toC h‖ :=
    mul_le_mul hq (one_le_norm_toC hh) zero_le_one (norm_nonneg _)
  have h4 : (5 : ℝ) ≤ c.len := by linarith
  have h5 : 5 ≤ c.len := by exact_mod_cast h4
  omega

end FlowStep

open AlignedRotor FlowStep X24e in
theorem flowOnStep_holds : flowOnStep := by
  intro q h hq hh c n
  classical
  have hlen := two_lt_len hq hh c
  have refl : ∀ a : Z2, Cong q a a := fun a => ⟨0, by rw [X24a.mulG_zero, add_zero]⟩
  rw [X24e.stepVal_flow, Finset.sum_sub_distrib]
  have out : ∀ m ∈ Finset.range c.len, (if Cong q (c.x m) (c.x n) ∧ c.d m = c.d n then (1 : ℝ) else 0)
      = if m = n % c.len then 1 else 0 := by
    intro m hm
    have hv := visit c n m (c.x n) (refl _) (Finset.mem_range.1 hm)
    refine if_congr ⟨fun h' => hv.1 h'.1, fun h' => ⟨hv.2 h', ?_⟩⟩ rfl rfl
    rw [h', ← X24a.d_mod c n]
  have back : ∀ m ∈ Finset.range c.len,
      (if Cong q (c.x (m + 1)) (c.x n) ∧ c.d m = c.d n + 2 then (1 : ℝ) else 0) = 0 := by
    intro m hm
    refine if_neg fun ⟨h1, h2⟩ => ?_
    have opp : ∀ d : Fin 4, step (d + 2) = -step d := by decide
    -- the step before is taken from the end of the step `n`
    have h3 : Cong q (c.x m) (c.x (n + 1)) := by
      rw [c.next n, ← cong_add _ _ (-step (c.d n)), add_neg_cancel_right, ← opp, ← h2, ← c.next m]
      exact h1
    have h4 := (visit c (n + 1) m (c.x (n + 1)) (refl _) (Finset.mem_range.1 hm)).1 h3
    -- so the cycle turns back and is at the site of `n` again two steps later
    have h5 : c.d (n + 1) = c.d n + 2 := by rw [X24a.d_mod c (n + 1), ← h4, h2]
    have h6 : c.x (n + 2) = c.x n := by
      rw [c.next (n + 1), h5, c.next n, opp, add_neg_cancel_right]
    have h7 : Cong q (c.x ((n + 2) % c.len)) (c.x n) :=
      (cong_trans_iff (cong_mod c (n + 2))).1 (h6 ▸ refl _)
    have h8 := (visit c n _ (c.x n) (refl _) (Nat.mod_lt _ c.pos)).1 h7
    have h9 : c.len ∣ 2 := by
      have := (Nat.modEq_iff_dvd' (Nat.le_add_right n 2)).1 h8.symm
      rwa [Nat.add_sub_cancel_left] at this
    exact absurd (Nat.le_of_dvd two_pos h9) (not_le.2 hlen)
  rw [Finset.sum_congr rfl out, Finset.sum_congr rfl back, Finset.sum_const_zero, sub_zero,
    Finset.sum_ite_eq' (Finset.range c.len), if_pos (Finset.mem_range.2 (Nat.mod_lt _ c.pos))]

end FinalRotors

#print axioms FinalRotors.flowOnStep_holds
