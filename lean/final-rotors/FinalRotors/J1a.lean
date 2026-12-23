/- Two neighbouring labels have a common compatible gradient. -/
import FinalRotors.Interfaces

namespace FinalRotors

open AlignedRotor

theorem j1_common_holds : j1_common := by
  have up : ∀ (k : Z2) (j : Fin 2), Compatible (k + unitStep j) k := by
    intro k j i
    by_cases h : i = j
    · subst h; right; simp [unitStep]
    · left; simp [unitStep, h]
  have self : ∀ k : Z2, Compatible k k := fun k i => Or.inl (sub_self _)
  rintro k0 k1 ⟨j, h | h⟩
  · exact ⟨k0, self k0, h ▸ up k0 j⟩
  · exact ⟨k1, h ▸ up k1 j, self k1⟩

#print axioms j1_common_holds

end FinalRotors
