/-
Two statements: the sandpile is activated random walk on the woven lists, and from this the facts on
the finite-volume odometer follow.
-/
import PairedD1.Identification.Statements
import ArwPoint.PiecesB

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwSOdo

/-! ### The bridge to activated random walk -/

/-- The sandpile is activated random walk on the woven lists. -/
def WeavePiece : Prop :=
  ∀ (d : ℕ) [NeZero d] (lam : ℝ), 0 < lam →
    (∀ π : Site d → Bool, Measurable (weave π)) ∧
    (∀ (π : Site d → Bool) (a : Site d → ℕ → Fin d × Bool) (y : Site d) (k : ℕ),
      (arwModel d lam).arrow (weave π a) y k = a y k) ∧
    (∀ (Q : Finset (Site d)) (h : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool) (x : Site d),
      (ssmModel d).jumps Q h a x = (arwModel d lam).jumps Q h (weave (fun _ => false) a) x) ∧
    (∀ (Q : Finset (Site d)) (h : Site d → ℕ) (a : Site d → ℕ → Fin d × Bool),
      (∀ y ∈ Q, (ssmModel d).jumps Q h a y ≠ ⊤) → ∀ x,
      (ssmModel d).occ Q h a x = (arwModel d lam).occ Q h (weave (fun _ => false) a) x)

/-! ### The finite-volume odometer of the sandpile -/

/-- The facts on the finite-volume odometer of the sandpile, through the woven lists. -/
def SOdoPiece : Prop := ArrowPush → JumpsLeWalk → WalkMgf → WeavePiece → SOdoBasics

end ArwSOdo
