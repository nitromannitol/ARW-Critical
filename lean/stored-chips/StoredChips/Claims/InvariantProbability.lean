import StoredChips.Statements

/-!
An invariant probability of the matrix of a rule exists, and every height below `B` can go up by one.
The matrix may be periodic. Its period, its classes and the uniqueness of the invariant law are not
needed and not stated.
-/

namespace HeightStacks

open StoredChips (Rule)

/-- An invariant probability exists, and every height below `B` can go up by one. -/
def P1 : Prop :=
  ∀ R : Rule, (∃ mu : PMF (Fin (R.B + 1)), mu.bind R.K = mu) ∧
    ∀ h : Fin R.B, R.K h.castSucc h.succ ≠ 0

end HeightStacks
