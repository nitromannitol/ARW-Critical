/-
The release, one delivery at a time: the value is nonnegative and monotone in the weights of the
new bits and in the end value.
-/
import LongRange.StageBStepOne

namespace ArwLongrange.StepOne

universe u

/-- **R2a.** -/
theorem ValMono_holds : ValMono.{u} := by
  intro V _ _ P s p D hP hs0 hs1 hp0 hp1 w w' g g' hw hg n
  induction n with
  | zero => exact fun a q => hg a q
  | succ n ih =>
    intro a q
    cases h : q.find? (fun e => decide (e.2 ≤ D)) with
    | none =>
      simp only [val, h]
      exact hg a q
    | some e =>
      obtain ⟨x, k⟩ := e
      simp only [val, h]
      have c : ∀ y (b : Bool), 0 ≤ P x y * (if b then s else 1 - s) := fun y b =>
        mul_nonneg (hP x y) (by split <;> linarith)
      have hp : 0 ≤ 1 - p := sub_nonneg.2 hp1
      constructor
      · refine Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun b _ =>
          Finset.sum_nonneg fun i _ => ?_
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (c y b) (hw y b).1)
          (Nat.cast_nonneg _)) (pow_nonneg hp0 _)) (pow_nonneg hp _)) (ih _ _).1
      · refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun b _ =>
          Finset.sum_le_sum fun i _ => ?_
        have hw' : 0 ≤ w' y b := (hw y b).1.trans (hw y b).2
        refine mul_le_mul ?_ (ih _ _).2 (ih _ _).1 (mul_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (c y b) hw') (Nat.cast_nonneg _)) (pow_nonneg hp0 _)) (pow_nonneg hp _))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hw y b).2 (c y b)) (Nat.cast_nonneg _))
          (pow_nonneg hp0 _)) (pow_nonneg hp _)

end ArwLongrange.StepOne
