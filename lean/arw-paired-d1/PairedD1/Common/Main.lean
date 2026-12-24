/-
Number fluctuations in the wired stationary state on the line, for a general model.
-/

import ArwDensity.Defs

open Filter MeasureTheory ArwMonotonicity ArwDensity
open scoped Topology

namespace ArwHyper

/-- The integer interval `{x, ..., x + n - 1}` as a set of sites of `ℤ^1`. -/
def seg (x : ℤ) (n : ℕ) : Finset (Site 1) :=
  (Finset.Ico x (x + n)).map ⟨fun z _ => z, fun _ _ h => congrFun h 0⟩

/-- Number of occupied sites of `I` in a pattern on `V`. A site of `I` outside `V` is not
counted; the statements only use `I ⊆ V`. -/
def countIn (V I : Finset (Site 1)) (y : V → Bool) : ℕ :=
  (Finset.univ.filter fun v : V => (v : Site 1) ∈ I ∧ y v = true).card

/-- Number of occupied sites of `I` in a pattern on the whole line. -/
def countZ (I : Finset (Site 1)) (ω : Site 1 → Bool) : ℕ := (I.filter fun z => ω z = true).card

end ArwHyper
