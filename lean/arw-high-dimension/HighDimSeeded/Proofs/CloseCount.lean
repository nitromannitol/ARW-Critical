/-
In the binary tree at most `Σ_{j ≤ m} 3^j` vertices lie within genealogical distance `m` of a
given vertex: each such vertex is reached by at most `m` moves to the parent or to a child.
-/
import HighDimSeeded.UpperTrials
import HighDimSeeded.Proofs.Shared.Close

set_option autoImplicit false

namespace ArwHighDim.Seeded

theorem CloseCountStmt_holds : CloseCountStmt := by
  intro m v
  have hsub : {v' | Close m v v'} ⊆ (Close_ball m v : Set ℕ) := by
    intro v' h
    obtain ⟨a, h1, h2, h3⟩ := h
    exact Finset.mem_coe.2 (Close_mem_ball ⟨a, h2, h1, by omega⟩)
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast Close_card_ball m v

end ArwHighDim.Seeded
