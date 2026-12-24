import StoredChips

/-!
The statement of `Challenge.lean`, proved by the library.
-/

open StoredChips

namespace StoredChipsAudit

/-- The density theorem. -/
theorem density_theorem :
  ∀ (R : Rule) (d : ℕ) [NeZero d], ExistsUniqueStationary R d ∧
    ∃ ρ : ℝ, (R.K 0 1).toReal / (1 + (R.K 0 1).toReal) ≤ ρ ∧ ρ ≤ R.B ∧ Concentration R d ρ := by
  exact HeightStacks.densityTheorem

end StoredChipsAudit
