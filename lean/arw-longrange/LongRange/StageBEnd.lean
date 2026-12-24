/-
Pieces of the end of the proof which do not need the torus. Statements only.
-/
import Mathlib

namespace ArwLongrange.Forest

/-- **Interpolation in the killing parameter.** A function which is close to a Laurent polynomial of
bounded degree on `[1/16, 1]`, and small on `[1/16, 1/8]`, is small at `1`. This carries the identity
of the constants from strong killing to no killing.

Route: `Q` is at most `2 η` on `[1/16, 1/8]`; Lagrange interpolation at `K + 1` fixed points of this
interval bounds `Q(1)`. -/
def InterpolatePiece : Prop :=
  ∀ K M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : ℝ → ℝ) (Q : Polynomial ℝ) (η : ℝ), Q.natDegree ≤ K →
    0 ≤ η → (∀ p ∈ Set.Icc (1 / 16 : ℝ) 1, |F p - Q.eval p / p ^ M| ≤ η) →
      (∀ p ∈ Set.Icc (1 / 16 : ℝ) (1 / 8), |F p| ≤ η) → |F 1| ≤ C * η

end ArwLongrange.Forest
