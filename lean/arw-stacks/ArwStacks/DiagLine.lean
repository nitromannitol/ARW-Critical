/-
Dimension one: the diagonal of the Green matrix of a subset of an interval of length `m` is at
most `2 m`.
-/
import ArwStacks.DiagDist

open ArwMonotonicity ArwDensity

namespace ArwStacks

def DiagLine : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ (z : Site 1) (V : Finset (Site 1)), V ⊆ ArwDensity.shift 1 z (cube 1 m) →
    ∀ j : V, greenMat 1 V j j ≤ 2 * (m : ℝ)

theorem DiagLine_holds : DiagLine := by
  intro m _ z V hV j
  have hmem : ∀ x : Site 1, x ∈ ArwDensity.shift 1 z (cube 1 m) → z 0 ≤ x 0 ∧ x 0 < z 0 + m := by
    intro x hx
    unfold ArwDensity.shift at hx
    rw [Finset.mem_map_equiv] at hx
    simp only [cube, Fintype.mem_piFinset, Fin.forall_fin_one, Finset.mem_Ico, Equiv.addRight_symm,
      Equiv.coe_addRight, Pi.add_apply, Pi.neg_apply] at hx
    omega
  -- The site just left of the interval is outside `V`, at distance at most `m`.
  set y : Site 1 := fun _ => z 0 - 1 with hydef
  have hy : y ∉ V := fun h => by
    have := (hmem _ (hV h)).1
    simp only [hydef] at this
    omega
  have h := DiagDist_holds 1 le_rfl V j y hy
  rw [Fin.sum_univ_one, Nat.cast_one, mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  have hj := hmem _ (hV j.2)
  have h1 : 0 ≤ (j : Site 1) 0 - y 0 ∧ (j : Site 1) 0 - y 0 ≤ (m : ℤ) := by
    simp only [hydef]
    omega
  have h2 : (0 : ℝ) ≤ ((j : Site 1) 0 : ℝ) - (y 0 : ℝ) ∧
      ((j : Site 1) 0 : ℝ) - (y 0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
  exact (abs_of_nonneg h2.1).trans_le h2.2

end ArwStacks
