/-
The accepted delivery. In the state whose first queue entry has been turned into the direction `e`
the potential of a complete record is unchanged; an accepted delivery at relative depth `H` of a
record changes its potential to a function of the direction and the four bits whose mean is the old
potential, and it changes no other complete record.
-/
import HighDimSeeded.Lower.Proofs.ChildRun

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open ArwHighDim.Seeded.Init (ADraw wt)
open scoped ENNReal Matrix

namespace ArwHighDim.Seeded.Lower.LowerCut

namespace ChildRun

open ChildPot

/-- The turned state has the potentials of the given one. If its first delivery is accepted, a
complete record other than the ancestor `ChildPot.anc H w` keeps its potential, and the potential of
that ancestor becomes a function `f` of the direction and the bits with mean the old potential. -/
def PotAcceptStmt : Prop :=
  ∀ (d n H : ℕ), 1 ≤ H → 2 ^ (H + 1) ≤ d → H ≤ n → ∀ lam r p : ℝ, 0 < lam →
    r ∈ Set.Icc (0 : ℝ) 1 → p ∈ Set.Icc (0 : ℝ) 1 →
    ∀ (V : State H → ℝ) (B : ℝ), 0 ≤ B → (∀ t, |V t| ≤ B) →
    ∀ (P : Exp d n × List (Rec d n)), St H P →
    ∀ (y : Torus d n) (w : Vtx) (rest : List (Torus d n × Vtx)),
      P.1.queue = (y, w) :: rest → P.1.forest = true →
    ∀ q ∈ P.2, Complete H P q →
      (∀ e : Fin d × Bool,
        pot lam r p H V (turn w e P) (turnRec w e q) = pot lam r p H V P q) ∧
      (q.2.1 ≠ ChildPot.anc H w → ∀ (e : Fin d × Bool) (D : Drw d) (y' : Torus d n),
        (turn w e P).1.queue.head? = some (y', w) → (turn w e P).1.accepts H y' w →
        pot lam r p H V (dstep (fun _ => D) H (turn w e P)) (turnRec w e q)
          = pot lam r p H V P q) ∧
      (q.2.1 = ChildPot.anc H w → ∃ f : ADraw d → ℝ, (∀ v, |f v - pot lam r p H V P q| ≤ 4 * B) ∧
        ∑ v, wt (sOf lam) r p v * f v = pot lam r p H V P q ∧
        ∀ (e : Fin d × Bool) (D : Drw d) (y' : Torus d n),
          (turn w e P).1.queue.head? = some (y', w) → (turn w e P).1.accepts H y' w →
          pot lam r p H V (dstep (fun _ => D) H (turn w e P)) (turnRec w e q)
            = f (e, D.2.1, D.1, (D.2.2 0).2, (D.2.2 1).2))

end ChildRun

end ArwHighDim.Seeded.Lower.LowerCut
