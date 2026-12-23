import FinalRotors.S2

/-!
# The top arrows of the rotated counts have no cycle
-/

namespace FinalRotors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor

theorem topDir_add_one (m : ℕ) : topDir ((m + 1 : ℕ) : ℤ) + 1 = topDir (m : ℤ) := by
  rw [← departureDir_eq_topDir]
  cases m with
  | zero => decide
  | succ k =>
    rw [← departureDir_eq_topDir]
    have key : ∀ r : Fin 4, (![0, 3, 2, 1] : Fin 4 → Fin 4) (r + 1) + 1
        = (![0, 3, 2, 1] : Fin 4 → Fin 4) r := by decide
    have h : (⟨(k + 1) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4)
        = ⟨k % 4, Nat.mod_lt _ (by norm_num)⟩ + 1 := by
      apply Fin.ext
      rw [Fin.val_add]
      show (k + 1) % 4 = (k % 4 + 1) % 4
      omega
    unfold departureDir
    rw [h]
    exact key _

theorem mulI_add_step (x : Fin 2 → ℤ) (d : Fin 4) :
    mulI (x + step d) = mulI x + step (d + 1) := by
  funext i
  fin_cases d <;> fin_cases i <;> simp [mulI, step] <;> ring

/-- At a site whose image has fired, turning the rotated top arrow gives the top arrow there. -/
theorem mulI_topSite_rotCount {n : ℕ} {A : Set (Fin 2 → ℤ)} {u : (Fin 2 → ℤ) → ℕ}
    (h : IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u) (x : Fin 2 → ℤ)
    (hx : 0 < u (mulI x)) :
    mulI (topSite (fun y => (rotCount A u y : ℤ)) x)
      = topSite (fun y => (u y : ℤ)) (mulI x) := by
  have hmem := used_mem h _ hx
  have hr : rotCount A u x = u (mulI x) + 1 := by
    unfold rotCount
    rw [Set.indicator_of_mem hmem]
    rfl
  unfold topSite
  beta_reduce
  rw [mulI_add_step, hr, topDir_add_one]

theorem acyclicOn_rotCount_holds : acyclicOn_rotCount := by
  intro n A u hagg x hcyc
  refine AggregateAcyclic_holds n A u hagg (mulI x) (Relation.TransGen.lift mulI ?_ _ _ hcyc)
  rintro a b ⟨ha, hb, hab⟩
  refine ⟨ha, hb, ?_⟩
  rw [hab]
  exact mulI_topSite_rotCount hagg a ha

end FinalRotors

#print axioms FinalRotors.acyclicOn_rotCount_holds
