/-
`WJReachPiece`: the jumps of the chosen order are counted by `Reach`. A jump of the chosen order
makes its target active, so the target is visited and lies in `S`.
-/
import Threshold.WJLegal
import Threshold.SleeperVisit

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwThreshold

variable {d : ℕ}

/-- The number of jumps as a sum over any set which contains the toppled sites. -/
lemma jumpCount_eq_sum (ω : Env d) (l : List (Site d)) (s : Finset (Site d))
    (hs : l.toFinset ⊆ s) :
    jumpCount ω l = ∑ x ∈ s, jumpsOut d (stk ω) x (l.count x) := by
  refine Finset.sum_subset hs fun x _ hx => ?_
  rw [List.count_eq_zero.2 (by simpa using hx)]
  rfl

private lemma jumpsOut_succ_shift (ω : Env d) (x : Site d) (k : ℕ) :
    jumpsOut d (stk ω) x (k + 1)
      = jumpsOut d (stk (ω.1, shiftAt x ω.2)) x k + (if ω.2 x 0 = none then 0 else 1) := by
  unfold jumpsOut stk shiftAt
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
  simp only [Function.update_self, ne_eq, ite_not]

/-- One toppling more in front: its own jump, and the jumps along the shifted instructions. -/
lemma jumpCount_cons (ω : Env d) (x : Site d) (l : List (Site d)) :
    jumpCount ω (x :: l)
      = (if ω.2 x 0 = none then 0 else 1) + jumpCount (ω.1, shiftAt x ω.2) l := by
  have hx : x ∈ (x :: l).toFinset := by simp
  have hl : l.toFinset ⊆ (x :: l).toFinset := by
    rw [List.toFinset_cons]
    exact Finset.subset_insert _ _
  rw [jumpCount_eq_sum ω (x :: l) _ Finset.Subset.rfl, jumpCount_eq_sum _ l _ hl,
    ← Finset.add_sum_erase _ _ hx, ← Finset.add_sum_erase _ _ hx, List.count_cons_self,
    jumpsOut_succ_shift]
  have e : ∑ y ∈ (x :: l).toFinset.erase x, jumpsOut d (stk ω) y ((x :: l).count y)
      = ∑ y ∈ (x :: l).toFinset.erase x,
          jumpsOut d (stk (ω.1, shiftAt x ω.2)) y (l.count y) := by
    refine Finset.sum_congr rfl fun y hy => ?_
    have h : y ≠ x := (Finset.mem_erase.1 hy).1
    rw [List.count_cons_of_ne h.symm]
    unfold jumpsOut
    refine congrArg _ (Finset.filter_congr fun j _ => ?_)
    simp only [stk, shiftAt, Function.update_of_ne h]
  rw [e]
  ring

private lemma reach_after (ω : Env d) (S : Finset (Site d)) (hV : Visited ω ⊆ ↑S) (T : ℕ) :
    ∀ (m : List (Site d)), LegalFor (fun _ => 1) ω m → ∀ k : ℕ,
      k ≤ jumpCount (ω.1, rest ω m) (chosen S T (runList ω m).1 (rest ω m)) →
        Reach S T (runList ω m).1 (rest ω m) k := by
  induction T with
  | zero =>
    intro m _ k hk
    simpa [chosen, jumpCount, Reach] using hk
  | succ T ih =>
    intro m hm k hk
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exact Or.inl h0
    cases h : pick S (runList ω m).1 with
    | none =>
      have e : chosen S (T + 1) (runList ω m).1 (rest ω m) = [] := by simp [chosen, h]
      rw [e] at hk
      simp only [jumpCount, List.toFinset_nil, Finset.sum_empty] at hk
      omega
    | some x =>
      have e : chosen S (T + 1) (runList ω m).1 (rest ω m)
          = x :: chosen S T (runList ω (m ++ [x])).1 (rest ω (m ++ [x])) := by
        simp only [chosen, h]
        rw [useInstr_rest, shiftAt_rest]
      have hm' : LegalFor (fun _ => 1) ω (m ++ [x]) :=
        (legalFor_snoc _ ω m x).2 ⟨hm, Nat.one_le_cast.2 (pick_some h).2⟩
      rw [e, jumpCount_cons] at hk
      simp only [shiftAt_rest] at hk
      refine Or.inr ⟨x, h, ?_⟩
      cases hins : rest ω m x 0 with
      | none =>
        refine Or.inl ⟨rfl, ?_⟩
        have hu := useInstr_rest ω m x
        rw [hins] at hu
        rw [hu, shiftAt_rest]
        exact ih _ hm' k (by rwa [ite_eq_left hins, Nat.zero_add] at hk)
      | some p =>
        have hu := useInstr_rest ω m x
        rw [hins] at hu
        refine Or.inr ⟨p, rfl, ?_, ?_⟩
        · refine hV ⟨m ++ [x], legal_iff_legalFor.2 hm', ?_⟩
          rw [← hu]
          exact SleeperMean.actives_useInstr_target (nbr x p) x p _ rfl
        · rw [hu, shiftAt_rest]
          refine ih _ hm' (k - 1) ?_
          rw [ite_eq_right (by rw [hins]; exact Option.some_ne_none p)] at hk
          omega

theorem wjReach_holds : WJReachPiece := by
  intro d ω S hV T k hk
  have e : (runList ω ([] : List (Site d))).1 = initState ω.1 := rfl
  have h := reach_after ω S hV T [] (legalFor_nil _ ω) k
  rw [e, rest_nil] at h
  exact h hk

end ArwThreshold
