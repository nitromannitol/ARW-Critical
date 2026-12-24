/-
The stored bits of the release tree: a delivery sets the bit to `0` or to asleep.
-/
import HighDimSeeded.Lower.Cuts.RedirectTree

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-- If every site holds the bit `0` or is asleep, this stays so after any list of deliveries. -/
lemma bitsRun_stable (t : List (Fin 2) → TreeDatum d) (l : List (Torus d n × List (Fin 2)))
    (c : Conf (Torus d n)) (hc : ∀ x, c x = some 0 ∨ c x = none) (x : Torus d n) :
    bitsRun t c l x = some 0 ∨ bitsRun t c l x = none := by
  induction l generalizing c with
  | nil => exact hc x
  | cons v l ih =>
    refine ih (Function.update c v.1 (if (t v.2).1 then none else some 0)) fun y => ?_
    by_cases hy : y = v.1
    · subst hy
      rw [Function.update_self]
      split <;> simp
    · rw [Function.update_of_ne hy]
      exact hc y

end ArwHighDim.Seeded.Lower.LowerCut
