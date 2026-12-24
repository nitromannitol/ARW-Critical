/-
The two halves of `WalkFresh` (`Avalanche/Statements.lean`), word for word, and `WalkFresh` from them.
-/
import PairedD1.Avalanche.Statements

open MeasureTheory ArwStacks ArwPoint
open scoped Topology ENNReal Classical

namespace ArwPaired

open Av

/-- One walk between two ends stops, and the law of the end where it stops. -/
def WalkExit : Prop :=
  ∀ lo x hi : ℤ, lo < x → x < hi →
    (∀ᵐ l ∂fair, (outTimes lo hi l (x, fun _ => 0)).Nonempty) ∧
    fair.real {l | (walk lo hi l (x, fun _ => 0)).1 = hi} = ((x : ℝ) - lo) / ((hi : ℝ) - lo)

/-- Walks made one after another on the same lists are independent walks on fresh lists, and the
unused lists are fresh and independent of them. -/
def WalksLaw : Prop :=
  ∀ (lo : ℤ) (ws : List (ℤ × ℤ)), (∀ w ∈ ws, lo < w.1 ∧ w.1 < w.2) →
    Measure.map (fun l =>
        (fun i : Fin ws.length => (walks lo l ws fun _ => 0).1[i.1]?.getD (0, fun _ => 0),
          unused l (walks lo l ws fun _ => 0).2)) fair
      = (Measure.pi fun i : Fin ws.length =>
          Measure.map (fun l => walk lo ws[i].2 l (ws[i].1, fun _ => 0)) fair).prod fair

theorem walkFresh_of (h1 : WalkExit) (h2 : WalkExit → WalksLaw) : WalkFresh := ⟨h1, h2 h1⟩

end ArwPaired
