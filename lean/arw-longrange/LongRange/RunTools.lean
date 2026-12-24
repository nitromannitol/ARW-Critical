/-
Shared facts on a list of topplings: the last toppling, and the number of instructions which each
site has used.
-/
import LongRange.ShortPieces

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short
namespace RunTools

variable {d : ℕ}

lemma run_snoc (η : Site d → Option ℕ) (ins : Site d → ℕ → Step d) (l : List (Site d))
    (z : Site d) : run η ins (l ++ [z]) = topple ins (run η ins l) z := by
  simp [run, List.foldl_append]

/-- After the topplings `l`, each site has used as many instructions as it occurs in `l`. -/
lemma run_count (η : Site d → Option ℕ) (ins : Site d → ℕ → Step d) (l : List (Site d))
    (z : Site d) : (run η ins l).2 z = l.count z := by
  induction l using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton l a ih =>
    rw [run_snoc, List.count_append, List.count_singleton]
    by_cases h : z = a
    · subst h
      simp [topple, ih]
    · simp [topple, ih, h, Ne.symm h]

lemma run_snoc_fst (η : Site d → Option ℕ) (ins : Site d → ℕ → Step d) (l : List (Site d))
    (x : Site d) :
    (run η ins (l ++ [x])).1 = useStep x (ins x (l.count x)) (run η ins l).1 := by
  rw [run_snoc]
  simp only [topple, run_count]

end RunTools
end Short
end ArwLongrange
