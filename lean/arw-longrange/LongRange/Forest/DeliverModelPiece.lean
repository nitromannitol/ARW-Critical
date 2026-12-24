/-
`DeliverModelPiece` (lines 240-245 of the text): a forest with payments minus the difference made
by deferring has the mean of the model. Induction on the number of tries.
-/
import LongRange.StageBForest

namespace ArwLongrange.Forest

theorem DeliverModelPiece_holds : DeliverModelPiece := by
  intro G _ _ _ P s r p H E m k g T hm
  have hlog : 0 < Nat.log2 m := by
    rw [Nat.log2_def, ite_eq_left hm]; exact Nat.succ_pos _
  -- a number which is there has a parent with more than `m % 2` children
  have hkid : ∀ T : ℕ → TCell G, Present T m → m % 2 < ((T (m / 2)).kids : ℕ) := by
    intro T h
    simpa using h.2 0 hlog
  induction k generalizing T with
  | zero =>
    intro hk
    have hP : ¬ Present T m := fun h => by have := hkid T h; omega
    simp only [deliver, visitBack, ite_eq_right hP]
  | succ k ih =>
    intro hk
    by_cases hP : Present T m
    · have h1 := hkid T hP
      have hdrop : (((dropKid T m) (m / 2)).kids : ℕ) ≤ k + m % 2 := by
        have h2 : ((T (m / 2)).kids - 1 : Fin 3).val = ((T (m / 2)).kids : ℕ) - 1 :=
          Fin.val_sub_one_of_ne_zero fun h => by
            rw [h] at h1
            simp at h1
        simp only [dropKid, Function.update_self]
        omega
      rw [deliver, ite_eq_left hP]
      trans ∑ x : G, P x * acc s r p H g T m x
      · refine Finset.sum_congr rfl fun x _ => congrArg (P x * ·) ?_
        split_ifs with hB
        · rw [ih (dropKid T m) hdrop, sub_add_cancel]
        · rfl
      · rw [visitBack, ite_eq_left hP, tsum_fintype]
        rfl
    · rw [deliver, ite_eq_right hP, visitBack, ite_eq_right hP]

end ArwLongrange.Forest
