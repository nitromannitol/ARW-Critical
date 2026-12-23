import FinalRotors.S3

/-!
# The exceptional set, read from the two count lists
-/

namespace FinalRotors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor

theorem finalRotor_eq_step (v : (Fin 2 → ℤ) → ℕ) (x : Fin 2 → ℤ) :
    finalRotor v x = step (departureDir (v x + 3)) := by
  unfold finalRotor
  rw [head_alignedStack, add_sub_cancel_left]

theorem mulI_step (d : Fin 4) : mulI (step d) = step (d + 1) := by
  funext i
  fin_cases d <;> fin_cases i <;> simp [mulI, step]

theorem departureDir_add_one_iff (p q : ℕ) :
    departureDir (q + 3) = departureDir (p + 3) + 1 ↔ ((q : ℤ) + 1 - p) % 4 = 0 := by
  have h : ∀ a b : ℕ, departureDir a = departureDir b + 1 ↔ (a % 4 + 1) % 4 = b % 4 := by
    intro a b
    have key : ∀ r s : Fin 4, (![0, 3, 2, 1] : Fin 4 → Fin 4) r
        = (![0, 3, 2, 1] : Fin 4 → Fin 4) s + 1 ↔ (r.val + 1) % 4 = s.val := by decide
    exact key ⟨a % 4, Nat.mod_lt _ (by norm_num)⟩ ⟨b % 4, Nat.mod_lt _ (by norm_num)⟩
  rw [h]
  omega

theorem mem_exceptional_iff_holds : mem_exceptional_iff := by
  intro n A u hagg x hx
  have hle := ((rotCount_bounds_holds n A u hagg).1 x).1
  have hrot : rotCount A u x = u (mulI x) + A.indicator 1 (mulI x) := rfl
  have hmain : finalRotor u (mulI x) = mulI (finalRotor u x)
      ↔ ((u (mulI x) : ℤ) + 1 - u x) % 4 = 0 := by
    rw [finalRotor_eq_step, finalRotor_eq_step, mulI_step, step_injective.eq_iff]
    exact departureDir_add_one_iff _ _
  have hex : x ∈ exceptionalSet A u ↔ ¬ ((u (mulI x) : ℤ) + 1 - u x) % 4 = 0 := by
    rw [← hmain]
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  rw [hex]
  by_cases hix : mulI x ∈ A
  · have h1 : rotCount A u x = u (mulI x) + 1 := by
      rw [hrot, Set.indicator_of_mem hix]; rfl
    rw [h1]
    push_cast
    exact ⟨fun h => Or.inr h, fun h => h.resolve_left (not_not_intro hix)⟩
  · have h0 : u (mulI x) = 0 := by
      by_contra h
      exact hix (used_mem hagg _ (Nat.pos_of_ne_zero h))
    have h1 : u x = 0 := by
      rw [hrot, Set.indicator_of_notMem hix, h0] at hle
      omega
    refine ⟨fun _ => Or.inl hix, fun _ => ?_⟩
    rw [h0, h1]
    decide

end FinalRotors

#print axioms FinalRotors.mem_exceptional_iff_holds
