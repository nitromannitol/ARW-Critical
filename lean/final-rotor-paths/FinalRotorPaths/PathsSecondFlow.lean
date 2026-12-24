import FinalRotorPaths.PathsInterval

/-!
# The second flow (`rowP3`)
-/

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit

/-- The top direction depends on the count modulo four only, and on all of it. -/
theorem topDir_eq_iff (m m' : ℤ) : topDir m = topDir m' ↔ (m' - m) % 4 = 0 := by
  have key : ∀ r s : Fin 4, (![1, 0, 3, 2] : Fin 4 → Fin 4) r = (![1, 0, 3, 2] : Fin 4 → Fin 4) s ↔ r = s := by
    decide
  unfold topDir
  rw [key, Fin.mk.injEq]
  omega

/-- The unit arrow to the right of the top direction at the count `m`, minus the one at `m + D`, is the difference of
the two interval indicators at the directions `q` and `q + 1`. -/
theorem arrow_sub_eq_interval (q : Fin 4) (m : ℤ) (D : ℕ) (hD : D ≤ 4) :
    ((if topDir m - 1 = q then (1 : ℤ) else 0) - (if topDir (m + D) - 1 = q then 1 else 0))
      = (dep q (m + D) - dep q m) - (dep (q + 1) (m + D) - dep (q + 1) m) := by
  have h1 : topDir m = topDir (m % 4) := by
    rw [topDir_eq_iff]
    omega
  have h2 : topDir (m + D) = topDir (m % 4 + D) := by
    rw [topDir_eq_iff]
    omega
  have h3 : ∀ d, dep d (m + D) - dep d m = dep d (m % 4 + D) - dep d (m % 4) := by
    intro d
    unfold dep
    omega
  rw [h1, h2, h3, h3]
  have h0 : 0 ≤ m % 4 := Int.emod_nonneg _ (by norm_num)
  have h4 : m % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
  generalize m % 4 = r at h0 h4 ⊢
  interval_cases r <;> interval_cases D <;> fin_cases q <;> decide

/-- The corner `q + 1` of a face is one step `q` after its corner `q`. -/
theorem faceCorner_add_step (f : Z2) (q : Fin 4) : faceCorner f q + step q = faceCorner f (q + 1) := by
  funext i
  fin_cases q <;> fin_cases i <;> simp [faceCorner, step, Matrix.vecHead, Matrix.vecTail]

theorem rowP3_holds : rowP3 := by
  intro n A u hagg
  have hb := (rotCount_bounds_holds n A u hagg).1
  have hv : ∀ x, (rotCount A u x : ℤ) = (u x : ℤ) + ((rotCount A u x - u x : ℕ) : ℤ) := by
    intro x
    have := (hb x).1
    omega
  have h1 : ∀ (x : Z2) (q : Fin 4),
      secondArrow (fun y => (u y : ℤ)) (fun y => (rotCount A u y : ℤ)) x q
        = rotK A u x q - rotK A u x (q + 1) := by
    intro x q
    unfold secondArrow rotK
    beta_reduce
    rw [hv x]
    exact arrow_sub_eq_interval q _ _ (by have := (hb x).2; omega)
  refine ⟨h1, fun f => ?_, fun x hx => ?_⟩
  · simp only [h1, diffF, Finset.sum_sub_distrib]
    congr 1
    simp only [faceCorner_add_step]
    have h2 : ∀ q : Fin 4, q + 1 + 1 = q + 2 := by decide
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin 4)) fun q => rotK A u (faceCorner f q) (q + 1)]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Equiv.coe_addRight, h2]
  · have hxA : x ∈ A := used_mem hagg x hx
    have hix : mulI x ∈ A := by
      by_contra h
      have h0 : u (mulI x) = 0 := by
        by_contra h'
        exact h (used_mem hagg _ (Nat.pos_of_ne_zero h'))
      have h2 : rotCount A u x = 0 := by
        show u (mulI x) + A.indicator 1 (mulI x) = 0
        rw [h0, Set.indicator_of_notMem h]
        rfl
      have := (hb x).1
      omega
    have h := topDir_eq_iff (u x : ℤ) (rotCount A u x : ℤ)
    rw [mem_exceptional_iff_holds n A u hagg x hxA]
    exact ⟨fun h' h'' => h'.resolve_left (not_not_intro hix) (h.1 h''), fun h' => Or.inr fun h'' => h' (h.2 h'')⟩

end FinalRotors

#print axioms FinalRotors.rowP3_holds
