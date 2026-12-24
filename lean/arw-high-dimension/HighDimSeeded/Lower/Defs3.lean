/-
A release read as a tree of directions, on any vertex set and with sites held: the definitions which
`HeldReadStmt` (`Pieces3`) uses.

Module `HighDimSeeded.Lower.Defs3`. "o." is orders.tex (SHA256 173b5ae64274).
-/
import HighDimSeeded.Lower.Defs2

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold
open scoped ENNReal

namespace ArwHighDim.Seeded.Lower.LowerCut

/-- The addresses of the deliveries of depth `≤ b`. -/
abbrev Node (b : ℕ) := {v : List (Fin 2) // v.length ≤ b}

noncomputable instance (b : ℕ) : Fintype (Node b) := (List.finite_length_le (Fin 2) b).fintype

/-- One direction for each address. -/
abbrev Steps (d b : ℕ) := Node b → Fin d × Bool

/-- Independent bits of density `r`. -/
noncomputable def bitLaw (d n : ℕ) (r : ℝ) : Measure (Torus d n → Bool) :=
  Measure.pi fun _ => coin01 r

section Run
variable {V : Type} [DecidableEq V] {m b : ℕ}

/-- The data of one address: the new bit and the two retentions. -/
abbrev NodeDatum := Bool × (Fin 2 → Bool)

/-- The site of the address `w`: follow the directions of its prefixes of length `≤ b`. -/
def addrSite (nxt : V → Fin m × Bool → V) (σ : Steps m b) (j : V) (w : List (Fin 2)) : V :=
  w.inits.tail.foldl (fun x u => if h : u.length ≤ b then nxt x (σ ⟨u, h⟩) else x) j

/-- The pending children, out of the first `k`, of the address `w`. -/
def runKids (w : List (Fin 2)) (c : NodeDatum) (k : ℕ) : List (List (Fin 2)) :=
  ((List.finRange 2).filter fun i => decide (i.val < k) && c.2 i).map fun i => w ++ [i]

/-- One delivery to the address `w`. A held site keeps one particle. -/
def runDeliver (π : List (Fin 2) → V) (H : Finset V) (D : List (Fin 2) → NodeDatum)
    (q : Conf V × List (List (Fin 2))) (w : List (Fin 2)) : Conf V × List (List (Fin 2)) :=
  if π w ∈ H then
    (Function.update q.1 (π w) (some 1),
      q.2 ++ runKids w (D w) (if q.1 (π w) = some 0 then 0 else 1))
  else
    (Function.update q.1 (π w) (if (D w).1 then none else some 0),
      q.2 ++ runKids w (D w)
        (1 + (if q.1 (π w) = none then 1 else 0) - if (D w).1 then 1 else 0))

/-- The release at the address `[]`, by generations. -/
def runLevels (π : List (Fin 2) → V) (H : Finset V) (D : List (Fin 2) → NodeDatum) (st : Conf V) :
    ℕ → Conf V × List (List (Fin 2))
  | 0 => (Function.update st (π []) (if (D []).1 then none else some 0),
      runKids [] (D []) (if (D []).1 then 0 else 1))
  | k + 1 =>
    let q := runLevels π H D st k
    q.2.foldl (runDeliver π H D) (q.1, [])

/-- The states and the pending sites of the depths `≤ b₀`. -/
def runSeen (π : List (Fin 2) → V) (H : Finset V) (D : List (Fin 2) → NodeDatum) (st : Conf V)
    (b₀ : ℕ) : Fin (b₀ + 1) → Conf V × List V :=
  fun k => ((runLevels π H D st k).1, (runLevels π H D st k).2.map π)

/-- The data of the addresses of length `≤ b`, extended. -/
def extD (D : Node b → NodeDatum) (w : List (Fin 2)) : NodeDatum :=
  if h : w.length ≤ b then D ⟨w, h⟩ else (false, fun _ => false)

/-- `hitState` on an arbitrary vertex set. -/
def hitV (E : Finset V) (a : V → Bool) : Conf V :=
  fun x => if x ∈ E then some 1 else if a x then none else some 0

end Run

end ArwHighDim.Seeded.Lower.LowerCut
