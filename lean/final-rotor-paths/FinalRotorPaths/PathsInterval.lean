import FinalRotorPaths.RowsPaths
import FinalRotors.S4

/-!
# The interval rule and the source (`rowP1`)
-/

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor

/-- Between the counts `m` and `m + D`, `D ≤ 4`, there is one departure in each of the `D` directions which follow
`topDir m` clockwise, and none in the others. -/
theorem dep_add_eq_interval (d : Fin 4) (m : ℤ) (D : ℕ) (hD : D ≤ 4) :
    dep d (m + D) - dep d m = if (topDir m - d - 1 : Fin 4).val < D then 1 else 0 := by
  have ht : topDir m = topDir (m % 4) := by
    unfold topDir
    simp only [Int.emod_emod]
  have hs : dep d (m + D) - dep d m = dep d (m % 4 + D) - dep d (m % 4) := by
    unfold dep
    omega
  rw [ht, hs]
  have h0 : 0 ≤ m % 4 := Int.emod_nonneg _ (by norm_num)
  have h4 : m % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
  generalize m % 4 = r at h0 h4 ⊢
  interval_cases r <;> interval_cases D <;> fin_cases d <;> decide

theorem kInterval_holds : kInterval := by
  intro n A u hagg x d
  have hb := (rotCount_bounds_holds n A u hagg).1 x
  have hv : (rotCount A u x : ℤ) = (u x : ℤ) + ((rotCount A u x - u x : ℕ) : ℤ) := by omega
  unfold rotK
  rw [hv]
  exact dep_add_eq_interval d _ _ (by omega)

theorem originExceptional_holds : originExceptional := by
  intro n hn A u hagg
  have h0 : (0 : Fin 2 → ℤ) ∈ A := by
    by_cases hu : 0 < u 0
    · exact used_mem hagg 0 hu
    obtain ⟨l, -, hc, hA, rfl⟩ := hagg
    have hl : (0 : Fin 2 → ℤ) ∉ l := fun h => hu (List.count_pos_iff.2 h)
    have h1 := le_moveList_σ_of_notMem (StackState.init (Pi.single 0 (n : ℤ))) l 0 hl
    have h2 : (StackState.init (Pi.single 0 (n : ℤ))).σ (0 : Fin 2 → ℤ) = n := by
      simp [StackState.init]
    have h3 := hc 0
    rw [hA]
    show _ = (1 : ℤ)
    omega
  have hi : mulI 0 = 0 := by
    funext i
    fin_cases i <;> simp [mulI]
  have h1 : rotCount A u 0 = u 0 + 1 := by
    show u (mulI 0) + A.indicator 1 (mulI 0) = u 0 + 1
    rw [hi, Set.indicator_of_mem h0]
    rfl
  refine (mem_exceptional_iff_holds n A u hagg 0 h0).2 (Or.inr ?_)
  rw [h1]
  push_cast
  omega

/-- **P1.** -/
theorem rowP1_holds : rowP1 := ⟨kInterval_holds, originExceptional_holds⟩

end FinalRotors

#print axioms FinalRotors.rowP1_holds
