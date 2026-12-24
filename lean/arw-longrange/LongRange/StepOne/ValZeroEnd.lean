/-
The release, one delivery at a time: under the weights which force the bit at `j` to be zero, the
end value only matters where that bit is zero.
-/
import LongRange.StageBStepOne

namespace ArwLongrange.StepOne

universe u

/-- **R2a.** -/
theorem ValZeroEnd_holds : ValZeroEnd.{u} := by
  intro V _ _ P s p D j g n
  induction n with
  | zero =>
    intro a q ha
    simp [val, end0, ha]
  | succ n ih =>
    intro a q ha
    cases h : q.find? (fun e => decide (e.2 ≤ D)) with
    | none => simp [val, h, end0, ha]
    | some e =>
      obtain ⟨x, k⟩ := e
      simp only [val, h]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun i _ => ?_
      by_cases hyb : y = j ∧ b = true
      · obtain ⟨rfl, rfl⟩ := hyb
        simp [wZero]
      · congr 1
        apply ih
        by_cases hy : y = j
        · subst hy
          have : b = false := by simpa using hyb
          simp [this]
        · rw [Function.update_of_ne (Ne.symm hy)]
          exact ha

end ArwLongrange.StepOne
