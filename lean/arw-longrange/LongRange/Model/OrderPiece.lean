/-
`OrderPiece` (line 93 of the text): two legal lists which stabilize a set containing their sites
use every site equally often and end in the same configuration.
-/
import LongRange.ModelPieces

open ArwMonotonicity ArwDensity

namespace ArwLongrange

/-- The particles and the active particles at a site determine its state. -/
private lemma state_eq {o o' : Option ℕ} (hc : ArwMonotonicity.count o = ArwMonotonicity.count o')
    (ha : actives o = actives o') : o = o' := by
  rcases o with _ | k <;> rcases o' with _ | k' <;> simp [ArwMonotonicity.count, actives] at hc ha ⊢
    <;> omega

theorem OrderPiece_holds : OrderPiece := by
  intro hR hC hL V _ θ s η l l' S h1 hl hl' hS hS' hst hst'
  have mr : ∀ x j, MoveLe (s x j) (s x j) := fun _ _ => Or.inl rfl
  have cr : ∀ x, confRank (η x) ≤ confRank (η x) := fun _ => le_rfl
  have hle : ∀ x, l.count x ≤ l'.count x :=
    hL hR hC V θ θ s s η η l l' h1 (fun _ => le_rfl) mr cr hl fun y hy => hst' y (hS y hy)
  have hge : ∀ x, l'.count x ≤ l.count x :=
    hL hR hC V θ θ s s η η l' l h1 (fun _ => le_rfl) mr cr hl' fun y hy => hst y (hS' y hy)
  have heq : ∀ x, l.count x = l'.count x := fun x => le_antisymm (hle x) (hge x)
  refine ⟨heq, funext fun x => state_eq ?_ ?_⟩
  · have hperm : l.Perm l' := List.perm_iff_count.mpr heq
    have harr : arrivals s l x = arrivals s l' x := by
      unfold arrivals
      rw [List.toFinset_eq_of_perm _ _ hperm]
      exact Finset.sum_congr rfl fun y _ => by rw [heq y]
    have bal := (hR V s η).2.2.2.1 θ l h1 hl x
    have bal' := (hR V s η).2.2.2.1 θ l' h1 hl' x
    rw [heq x, harr] at bal
    omega
  · exact le_antisymm (hC hR V θ s s η η l l' h1 mr cr hl hle x (heq x).symm)
      (hC hR V θ s s η η l' l h1 mr cr hl' hge x (heq x))

end ArwLongrange
