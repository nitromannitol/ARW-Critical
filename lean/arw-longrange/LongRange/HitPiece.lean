/-
A site which has not been toppled and which a jump has hit holds an active particle: the toppling
which makes the jump puts an active particle there, and a toppling elsewhere keeps the site active.
-/
import LongRange.RunTools

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace Short

variable {d : ℕ}

private lemma hit_arrive (o : Option ℕ) : 0 < actives (arrive o) := by
  cases o <;> simp [arrive, actives]

private lemma hit_keep (z w : Site d) (s : Step d) (η : Site d → Option ℕ) (hwz : w ≠ z)
    (h : 0 < actives (η w)) : 0 < actives (useStep z s η w) := by
  cases s with
  | none => simpa [useStep, hwz] using h
  | some y =>
    simp only [useStep]
    by_cases hw : w = z + y
    · subst hw
      rw [Function.update_self]
      exact hit_arrive _
    · rwa [Function.update_of_ne hw, Function.update_of_ne hwz]

theorem HitPiece_holds : HitPiece := by
  intro d η ins l x y j hj hins _ h0
  induction l using List.reverseRecOn with
  | nil => simp at hj
  | append_singleton l z ih =>
    rw [List.count_append, List.count_singleton] at h0 hj
    have hz : z ≠ x + y := by
      intro h
      simp [h] at h0
    rw [RunTools.run_snoc]
    unfold topple
    by_cases hjl : j < l.count x
    · exact hit_keep z (x + y) _ _ hz.symm (ih hjl (by omega))
    · have hzx : z = x := by
        by_contra h
        simp [h] at hj
        omega
      subst hzx
      have hjc : l.count z = j := by
        simp at hj
        omega
      simp only [RunTools.run_count, hjc, hins, useStep, Function.update_self]
      exact hit_arrive _

end Short
end ArwLongrange
