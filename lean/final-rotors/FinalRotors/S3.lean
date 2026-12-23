import FinalRotors.S1
import FinalRotors.S2

/-!
# The rotated counts exceed the counts by at most four
-/

namespace FinalRotors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor

theorem mulI_four (x : Fin 2 → ℤ) : mulI (mulI (mulI (mulI x))) = x := by
  funext i
  fin_cases i <;> simp [mulI]

theorem rotCount_bounds_holds : rotCount_bounds := by
  intro n A u hagg
  have hle : ∀ x, u x ≤ rotCount A u x := by
    refine leastAction_counts_holds n A u hagg (rotCount A u) fun x => ?_
    rw [inflow_rotCount_holds n A u hagg x, sub_add_cancel]
    by_cases h : mulI (x - ![1, 0]) ∈ A
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      norm_num
  have hind : ∀ z, A.indicator (fun _ => (1 : ℤ)) z = ((A.indicator 1 z : ℕ) : ℤ) := by
    intro z
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]; rfl
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]; rfl
  have horb : ∀ x, ∑ k ∈ Finset.range 4,
      ((rotCount A u (mulI^[k] x) : ℤ) - (u (mulI^[k] x) : ℤ))
        = ∑ k ∈ Finset.range 4, A.indicator (fun _ => (1 : ℤ)) (mulI^[k] x) := by
    intro x
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Function.iterate_succ',
      Function.iterate_zero, Function.comp_apply, id_eq, rotCount, hind, mulI_four]
    push_cast
    ring
  refine ⟨fun x => ⟨hle x, ?_⟩, horb⟩
  have hnn : ∀ k ∈ Finset.range 4, (0 : ℤ)
      ≤ (rotCount A u (mulI^[k] x) : ℤ) - (u (mulI^[k] x) : ℤ) := by
    intro k _
    have := hle (mulI^[k] x)
    omega
  have h1 := Finset.single_le_sum hnn (Finset.mem_range.2 (by norm_num : 0 < 4))
  have h2 : ∑ k ∈ Finset.range 4, A.indicator (fun _ => (1 : ℤ)) (mulI^[k] x)
      ≤ ∑ _k ∈ Finset.range 4, (1 : ℤ) :=
    Finset.sum_le_sum fun k _ => Set.indicator_le_self' (fun _ _ => zero_le_one) _
  rw [horb x] at h1
  simp only [Function.iterate_zero, id_eq] at h1
  simp only [Finset.sum_const, Finset.card_range] at h2
  norm_num at h2
  omega

end FinalRotors

#print axioms FinalRotors.rotCount_bounds_holds
