/-
The two identities for the potential of a record which are about one state of the exploration
only: it vanishes when the record has just become complete, and it is `childTerm` when no delivery
is left in the queue.
-/
import HighDimSeeded.Lower.Proofs.ChildPot

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal Matrix

namespace ArwHighDim.Seeded.Lower.LowerCut

namespace ChildPot

/-- No record at relative depth `H` yet, and every retained jump to that depth waits in the queue:
the mean over the draws of those vertices is `M V` at the state of `q`. -/
def PotZeroStmt : Prop :=
  ∀ (d n H : ℕ), 1 ≤ H → 2 ^ (H + 1) ≤ d → ∀ lam r p : ℝ, 0 < lam → r ∈ Set.Icc (0 : ℝ) 1 →
    p ∈ Set.Icc (0 : ℝ) 1 → ∀ (V : State H → ℝ) (P : Exp d n × List (Rec d n)) (q : Rec d n),
      IsState (stateR H P.2 q) →
      (∀ k, 2 ^ H - 1 ≤ k → k < 2 ^ (H + 1) - 1 → heapR P.2 q k = none) →
      (∀ k, 2 ^ H - 1 ≤ k → k < 2 ^ (H + 1) - 1 →
        (heapR P.2 q (parent k)).any (fun v => keptO v.1.2.2 (childNo k)) = true →
          k ∈ pend H P q) →
      pot lam r p H V P q = 0

/-- Nothing left in the queue at relative depth `H`, and every child of `q` hangs in one of its two
slots: the potential is `childTerm`. -/
def PotEndStmt : Prop :=
  ∀ (d n H : ℕ), 1 ≤ H → ∀ (lam r p : ℝ) (V : State H → ℝ) (P : Exp d n × List (Rec d n))
    (q : Rec d n), (P.2.map fun c => c.2.1).Nodup → pend H P q = [] →
      (∀ c ∈ P.2, isChild q c = true → ∃ s < 2, childR P.2 q s = some c) →
      pot lam r p H V P q = childTerm H V ((matAt lam H r p (tauOf d)).mulVec V) P.2 q

end ChildPot

end ArwHighDim.Seeded.Lower.LowerCut
