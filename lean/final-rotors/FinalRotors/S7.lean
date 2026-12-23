import FinalRotors.S3
import AlignedRotor.Field

/-!
# The difference of the two currents
-/

namespace FinalRotors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor

theorem diffCurrent_holds : diffCurrent := by
  intro n A u hagg
  have hb := (rotCount_bounds_holds n A u hagg).1
  have hdep : ∀ (d : Fin 4) (x : Fin 2 → ℤ),
      0 ≤ dep d (rotCount A u x : ℤ) - dep d (u x : ℤ) ∧
        dep d (rotCount A u x : ℤ) - dep d (u x : ℤ) ≤ 1 := by
    intro d x
    have h := hb x
    unfold dep
    omega
  refine ⟨fun i x => ?_, fun x => ?_⟩
  · unfold cur
    have h1 := hdep (![0, 1] i) x
    have h2 := hdep (![2, 3] i) (x + unitStep i)
    beta_reduce
    rw [abs_le]
    omega
  · have hu := (StackField_holds (fun z => (u z : ℤ))).1 x
    have hw := (StackField_holds (fun z => (rotCount A u z : ℤ))).1 x
    have hsub : ∀ F G : Fin 2 → (Fin 2 → ℤ) → ℝ,
        divg (fun i y => F i y - G i y) x = divg F x - divg G x := by
      intro F G
      unfold divg
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h1 := inflow_rotCount_holds n A u hagg x
    have h2 := AggregateInflow_holds n A u hagg x
    have hcast : ∀ y : Fin 2 → ℤ, A.indicator (fun _ => (1 : ℝ)) y
        = ((A.indicator (fun _ => (1 : ℤ)) y : ℤ) : ℝ) := by
      intro y
      by_cases hy : y ∈ A
      · simp [Set.indicator_of_mem hy]
      · simp [Set.indicator_of_notMem hy]
    rw [hsub, hw, hu, h1, h2, hcast, hcast]
    push_cast
    ring

end FinalRotors

#print axioms FinalRotors.diffCurrent_holds
