/-
The definition of this library that the statements of the challenge use, restated under its library name. The code is
copied from `Thermodynamic/Statements.lean`, and the comparator rejects the solution if a definition used by a
statement differs.
-/
import ArwThermodynamicAudit.Vocabulary.Density

open ArwMonotonicity ArwDensity
open scoped Classical

namespace ArwThermodynamic

/-- `p` is a stationary law of the driven chain on `V`. -/
def IsStationary (d : ℕ) (lam : ℝ) (V : Finset (Site d)) (p : (V → Bool) → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧ driven d lam V p = p

end ArwThermodynamic
