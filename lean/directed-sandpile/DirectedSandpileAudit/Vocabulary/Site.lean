/-
Restated from `LatticeProb/Lattice/Site.lean` of the library Lattice-Probability: the two definitions that the statements use.
-/
import Mathlib

namespace LatticeProb

/-- A site of the lattice `ℤ^d`. -/
abbrev Site (d : ℕ) : Type := Fin d → ℤ

/-- The unit vector in direction `i`. -/
def unit {d : ℕ} (i : Fin d) : Site d := Pi.single i 1

end LatticeProb
