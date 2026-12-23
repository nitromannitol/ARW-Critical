import FinalRotors.D0
import AlignedRotor.Comparison

/-!
# Least action for lists of departure counts
-/

namespace FinalRotors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor

theorem leastAction_counts_holds : leastAction_counts := by
  intro n A u hagg v hv x
  obtain ⟨l, hl, -, -, rfl⟩ := hagg
  have key : ∀ m : List (Fin 2 → ℤ), IsLegalSeq alignedStack (StackState.init (Pi.single 0 (n : ℤ))) m →
      ∀ x, odometer m x ≤ v x := by
    intro m
    induction m using List.reverseRecOn with
    | nil => intro _ x; simp [odometer]
    | append_singleton m z ih =>
      intro hm x
      obtain ⟨hm', hz⟩ := (isLegalSeq_concat _ _ m z).1 hm
      have ih' := ih hm'
      have hlt : odometer m z < v z := by
        by_contra hcon
        have heq : odometer m z = v z := le_antisymm (ih' z) (not_lt.1 hcon)
        set S : Finset (Fin 2 → ℤ) := m.toFinset ∪ Finset.univ.image (fun d => z - step d) with hS
        have hsum := moveList_σ_eq_sum alignedStack (Pi.single 0 (n : ℤ)) m S
          (fun y hy => Finset.mem_union_left _ (List.mem_toFinset.2 hy)) z
        have hle : ∑ y ∈ S, (arrowCount alignedStack y z (odometer m y) : ℤ)
            ≤ ∑ y ∈ S, (arrowCount alignedStack y z (v y) : ℤ) :=
          Finset.sum_le_sum fun y _ => by exact_mod_cast arrowCount_mono _ y z (ih' y)
        have harr : ∑ y ∈ S, (arrowCount alignedStack y z (v y) : ℤ)
            = ∑ d : Fin 4, dep d (v (z - step d)) := by
          simp only [arrowCount_alignedStack]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_ite_eq', if_pos]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ d))
        have h1 := hv z
        unfold inflow at h1
        beta_reduce at h1
        rw [Pi.single_apply] at hsum
        omega
      rw [odometer_concat]
      split_ifs with hxz
      · subst hxz
        omega
      · simpa using ih' x
  exact key l hl x

end FinalRotors

#print axioms FinalRotors.leastAction_counts_holds
