/-
The deterministic facts about the trials: each trial blocks at most `H` indices, and among three
successes there are one of type II and, `H` indices later or more, one of type I.
-/
import FinalRotors.G9d

namespace FinalRotors

theorem trialFacts_holds : trialFacts := by
  classical
  intro A H j0 m lam hH
  have inv : ∀ m,
      ((Finset.range m).filter fun k => A.admit (j0 + k) (dyadOf (A.level (j0 + k)) lam)).card
          + ((A.run H j0 m lam).free - (j0 + m)) ≤ H * (A.run H j0 m lam).trials ∧
      (2 ≤ (A.run H j0 m lam).succ → ∃ a, j0 ≤ a ∧ a + H ≤ (A.run H j0 m lam).free ∧ a < j0 + m ∧
        A.admit a (dyadOf (A.level a) lam) ∧ lam ∈ A.win a (dyadOf (A.level a) lam) false) ∧
      (3 ≤ (A.run H j0 m lam).succ → ∃ a b : ℕ, j0 ≤ a ∧ a + H ≤ b ∧ b < j0 + m ∧
        A.admit a (dyadOf (A.level a) lam) ∧ A.admit b (dyadOf (A.level b) lam) ∧
        lam ∈ A.win a (dyadOf (A.level a) lam) false ∧ lam ∈ A.win b (dyadOf (A.level b) lam) true) := by
    intro m
    induction m with
    | zero =>
      have e : A.run H j0 0 lam = ⟨j0, 0, 0⟩ := rfl
      simp [e]
    | succ m ih =>
      have next : A.run H j0 (m + 1) lam = A.step H (j0 + m) (A.run H j0 m lam) lam := by
        simp [Trials.run, List.range_succ, List.foldl_append]
      obtain ⟨count, two, three⟩ := ih
      rw [next, Finset.range_add_one, Finset.filter_insert]
      set st := A.run H j0 m lam with hst
      set j := j0 + m with hj
      by_cases trial : st.free ≤ j ∧ A.admit j (dyadOf (A.level j) lam)
      · have free := trial.1
        rw [Trials.step, if_pos trial, if_pos trial.2, Finset.card_insert_of_notMem (by simp)]
        dsimp only
        refine ⟨by rw [Nat.mul_add, Nat.mul_one]; omega, ?_⟩
        by_cases w : lam ∈ A.win j (dyadOf (A.level j) lam) (decide (st.succ % 2 = 0))
        · rw [if_pos w]
          constructor
          · intro h
            by_cases one : st.succ = 1
            · rw [one] at w
              exact ⟨j, by omega, le_rfl, by omega, trial.2, w⟩
            · obtain ⟨a, h1, h2, h3, h4, h5⟩ := two (by omega)
              exact ⟨a, h1, by omega, by omega, h4, h5⟩
          · intro h
            by_cases second : st.succ = 2
            · obtain ⟨a, h1, h2, h3, h4, h5⟩ := two (by omega)
              rw [second] at w
              exact ⟨a, j, h1, by omega, by omega, h4, trial.2, h5, w⟩
            · obtain ⟨a, b, h1, h2, h3, h4⟩ := three (by omega)
              exact ⟨a, b, h1, h2, by omega, h4⟩
        · rw [if_neg w, Nat.add_zero]
          constructor
          · intro h
            obtain ⟨a, h1, h2, h3, h4, h5⟩ := two h
            exact ⟨a, h1, by omega, by omega, h4, h5⟩
          · intro h
            obtain ⟨a, b, h1, h2, h3, h4⟩ := three h
            exact ⟨a, b, h1, h2, by omega, h4⟩
      · rw [Trials.step, if_neg trial]
        refine ⟨?_, fun h => ?_, fun h => ?_⟩
        · by_cases had : A.admit j (dyadOf (A.level j) lam)
          · have busy : j < st.free := lt_of_not_ge fun h => trial ⟨h, had⟩
            have one : st.free - (j0 + (m + 1)) + 1 = st.free - j := by
              show st.free - (j + 1) + 1 = st.free - j
              rw [Nat.sub_add_eq]
              exact Nat.sub_add_cancel (Nat.sub_pos_of_lt busy)
            rw [if_pos had, Finset.card_insert_of_notMem (by simp), Nat.add_assoc, Nat.add_comm 1, one]
            exact count
          · rw [if_neg had]
            exact le_trans (Nat.add_le_add_left (Nat.sub_le_sub_left (Nat.le_succ j) st.free) _) count
        · obtain ⟨a, h1, h2, h3, h4, h5⟩ := two h
          exact ⟨a, h1, h2, by omega, h4, h5⟩
        · obtain ⟨a, b, h1, h2, h3, h4⟩ := three h
          exact ⟨a, b, h1, h2, by omega, h4⟩
  obtain ⟨count, _, three⟩ := inv m
  exact ⟨le_trans (Nat.le_add_right _ _) count, three⟩

end FinalRotors

#print axioms FinalRotors.trialFacts_holds
