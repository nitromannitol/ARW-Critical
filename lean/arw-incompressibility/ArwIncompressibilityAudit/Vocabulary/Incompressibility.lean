/-
The definitions of this library that the statements of the challenge use, restated under their library names. The code is
copied from `Incompressibility/Statements.lean`, and the comparator rejects the solution if a definition used by a
statement differs.
-/
import ArwIncompressibilityAudit.Vocabulary.Density

open MeasureTheory Filter Topology
open scoped Classical
open ArwMonotonicity ArwDensity

namespace ArwIncompressibility

variable {d : ℕ}

/-- `{1, …, L}^d`. -/
def pcube (d L : ℕ) : Finset (Site d) := Fintype.piFinset fun _ => Finset.Icc (1 : ℤ) L

/-- The number of occupied sites of `B`. -/
noncomputable def occ (B : Finset (Site d)) (ω : Site d → Bool) : ℕ :=
  (B.filter fun i => ω i = true).card

/-- A pattern on `U`, read as vacant outside `U`. -/
noncomputable def zeroExt (U : Finset (Site d)) (x : U → Bool) : Site d → Bool :=
  fun i => if h : i ∈ U then x ⟨i, h⟩ else false

/-- The `π_U` probability of an event. -/
noncomputable def wiredPr (lam : ℝ) (U : Finset (Site d)) (E : Set (Site d → Bool)) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : U → Bool => zeroExt U x ∈ E), wired d lam U x

/-- At least `a * L^d` particles in the cube. -/
def upperEv (d L : ℕ) (a : ℝ) : Set (Site d → Bool) :=
  {ω | a * (L : ℝ) ^ d ≤ (occ (pcube d L) ω : ℝ)}

/-- At most `a * L^d` particles in the cube. -/
def lowerEv (d L : ℕ) (a : ℝ) : Set (Site d → Bool) :=
  {ω | (occ (pcube d L) ω : ℝ) ≤ a * (L : ℝ) ^ d}

end ArwIncompressibility
