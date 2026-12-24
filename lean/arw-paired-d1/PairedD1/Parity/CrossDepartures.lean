import PairedD1.Parity.BranchingCut

/-!
`CrossDepartures`, line 1823 of `paired.tex`.  For every edge, the walk has crossed it upwards
and downwards equally often, up to the difference of the sides on which it starts and ends.
-/

namespace ArwPaired.Parity

/-- The crossings of the edge between `k - 1` and `k` before time `T`: upwards minus downwards
is the change of the side of the edge on which the walk is. -/
private theorem CrossDepartures_edge (ω : ℕ → Bool) (k : ℤ) (T : ℕ) :
    (if k ≤ walkPos ω T then 1 else 0 : ℤ) - (if k ≤ -1 then 1 else 0)
      = (((Finset.range T).filter fun n => walkPos ω n = k - 1 ∧ ω n = true).card : ℤ)
        - (((Finset.range T).filter fun n => walkPos ω n = k ∧ ω n = false).card : ℤ) := by
  induction T with
  | zero =>
    have h0 : walkPos ω 0 = -1 := rfl
    rw [h0]
    simp
  | succ T ih =>
    have hstep : (if k ≤ walkPos ω (T + 1) then 1 else 0 : ℤ)
          - (if k ≤ walkPos ω T then 1 else 0)
        = (if walkPos ω T = k - 1 ∧ ω T = true then 1 else 0)
          - (if walkPos ω T = k ∧ ω T = false then 1 else 0) := by
      cases h : ω T
      · simp only [walkPos, h, and_true, and_false, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> omega
      · simp only [walkPos, h, and_true, and_false, Bool.true_eq_false, ↓reduceIte]
        split_ifs <;> omega
    rw [Finset.card_filter, Finset.card_filter] at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    push_cast at ih ⊢
    linarith

theorem CrossDepartures_holds : CrossDepartures := by
  intro r ω T ⟨hT, hin⟩
  have h0 : walkPos ω 0 = -1 := rfl
  have hT0 : T ≠ 0 := by
    rintro rfl
    rw [h0] at hT
    omega
  have hr : 0 < r := by
    have := hin 0 (Nat.pos_of_ne_zero hT0)
    rw [h0] at this
    omega
  have hc : ∀ j : Fin (r + 1), (j : ℕ) ≠ 0 → crossings r ω T j
      = ((Finset.range T).filter fun n => walkPos ω n = -((j : ℕ) : ℤ) ∧ ω n = false).card :=
    fun j hj => by
      unfold crossings
      rw [ite_eq_right hj]
  constructor
  · rw [hc _ (by rw [Fin.val_last]; omega), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro n hn ⟨h1, h2⟩
    have hn' := Finset.mem_range.1 hn
    rw [Fin.val_last] at h1
    have h3 : walkPos ω (n + 1) = -(r : ℤ) - 1 := by
      simp [walkPos, h1, h2, sub_eq_add_neg]
    rcases Nat.lt_or_ge (n + 1) T with h | h
    · have := (hin _ h).1
      omega
    · have e : n + 1 = T := by omega
      rw [e, hT] at h3
      omega
  · intro i
    have hsplit : departures ω T i
        = ((Finset.range T).filter fun n =>
              walkPos ω n = -((i : ℕ) + 1 : ℤ) ∧ ω n = true).card
          + ((Finset.range T).filter fun n =>
              walkPos ω n = -((i : ℕ) + 1 : ℤ) ∧ ω n = false).card := by
      unfold departures
      rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      cases ω n <;> simp
    have hleft : crossings r ω T i.succ
        = ((Finset.range T).filter fun n =>
              walkPos ω n = -((i : ℕ) + 1 : ℤ) ∧ ω n = false).card := by
      rw [hc i.succ (by simp)]
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    have hright : crossings r ω T i.castSucc
        = ((Finset.range T).filter fun n =>
              walkPos ω n = -((i : ℕ) + 1 : ℤ) ∧ ω n = true).card := by
      have he := CrossDepartures_edge ω (-((i : ℕ) : ℤ)) T
      have e1 : -((i : ℕ) : ℤ) - 1 = -((i : ℕ) + 1 : ℤ) := by ring
      rw [e1, hT, ite_eq_left (by omega : -((i : ℕ) : ℤ) ≤ 0)] at he
      by_cases hi : (i : ℕ) = 0
      · have h1 : crossings r ω T i.castSucc = 1 := by
          unfold crossings
          rw [ite_eq_left (by simpa using hi)]
        have h2 : ((Finset.range T).filter fun n =>
            walkPos ω n = -((i : ℕ) : ℤ) ∧ ω n = false).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro n hn ⟨h3, _⟩
          have := (hin n (Finset.mem_range.1 hn)).2
          omega
        rw [ite_eq_right (by omega : ¬ -((i : ℕ) : ℤ) ≤ -1), h2] at he
        omega
      · rw [ite_eq_left (by omega : -((i : ℕ) : ℤ) ≤ -1)] at he
        rw [hc i.castSucc (by simpa using hi), Fin.val_castSucc]
        omega
    rw [hsplit, hleft, hright]

end ArwPaired.Parity

#print axioms ArwPaired.Parity.CrossDepartures_holds
