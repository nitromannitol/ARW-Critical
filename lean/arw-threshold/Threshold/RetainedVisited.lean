import Threshold.Pieces
import Threshold.RunFacts
import Threshold.SleeperVisit

/-!
Retained edges lead to visited sites. The claimed jump is either used already, or the site is
toppled until it is: before the first jump a woken sleeper holds two particles.
-/

open ArwMonotonicity ArwDensity

namespace ArwThreshold

namespace RetainedVisited

variable {d : ℕ} {ω : Env d} {x : Site d}

/-- A jump used in a legal list leads to a visited site. -/
lemma visited_of_used {p : Fin d × Bool} {i : ℕ} (hp : ω.2 x i = some p)
    (l : List (Site d)) (hl : LegalFor (fun _ => 1) ω l) (hi : i < l.count x) :
    nbr x p ∈ Visited ω := by
  induction l using List.reverseRecOn with
  | nil => simp at hi
  | append_singleton l a ih =>
    by_cases h : i < l.count x
    · exact ih hl.of_append h
    obtain rfl : a = x := by
      by_contra ha
      rw [List.count_append, List.count_singleton, ite_eq_right (by simpa using ha)] at hi
      exact h hi
    rw [List.count_append, List.count_singleton_self] at hi
    obtain rfl : i = l.count a := by omega
    refine ⟨l ++ [a], legal_iff_legalFor.2 hl, ?_⟩
    rw [runList_snoc_fst, hp]
    exact SleeperMean.actives_useInstr_target _ a p _ rfl

/-- A sleeper which has only met sleep instructions is asleep or has two particles or more. -/
lemma woken (hx : x ≠ 0) (hb : ω.1 x = true) (l : List (Site d))
    (hl : LegalFor (fun _ => 1) ω l) (hs : ∀ i < l.count x, ω.2 x i = none) :
    (runList ω l).1 x = none ∨ ∃ n, (runList ω l).1 x = some (n + 2) := by
  induction l using List.reverseRecOn with
  | nil =>
    left
    change initState ω.1 x = none
    simp [initState, hx, hb]
  | append_singleton l a ih =>
    have hs' : ∀ i < l.count x, ω.2 x i = none := fun i hi =>
      hs i (hi.trans_le (by rw [List.count_append]; omega))
    have ih := ih hl.of_append hs'
    rw [runList_snoc_fst]
    by_cases ha : a = x
    · subst ha
      have h1 := ((legalFor_snoc _ _ _ _).1 hl).2
      rw [Nat.one_le_cast] at h1
      rcases ih with h | ⟨n, hn⟩
      · rw [h] at h1
        exact absurd h1 (by simp [actives])
      · right
        refine ⟨n, ?_⟩
        rw [hs (l.count a) (by rw [List.count_append, List.count_singleton_self]; omega)]
        simp only [useInstr, Function.update_self, hn]
        rfl
    · by_cases hins : ∀ p, ω.2 a (l.count a) = some p → nbr a p ≠ x
      · rwa [SleeperMean.useInstr_apply_of_ne x _ _ _ ha hins]
      push Not at hins
      obtain ⟨p, hp, rfl⟩ := hins
      right
      rw [hp]
      simp only [useInstr, Function.update_self, Function.update_of_ne (Ne.symm ha)]
      rcases ih with h | ⟨n, hn⟩
      · exact ⟨0, by rw [h]; rfl⟩
      · exact ⟨n + 1, by rw [hn]; rfl⟩

/-- An active site can be toppled until it has used `t` instructions, when all those before
`t - 1` are sleeps at a sleeper. -/
lemma topple_until {t : ℕ}
    (ht : 0 < t → x ≠ 0 ∧ ω.1 x = true ∧ ∀ i, i + 1 < t → ω.2 x i = none)
    (k : ℕ) (l : List (Site d)) (hl : LegalFor (fun _ => 1) ω l)
    (hact : 0 < actives ((runList ω l).1 x)) (hk : l.count x + k = t) :
    ∃ m, LegalFor (fun _ => 1) ω m ∧ 0 < actives ((runList ω m).1 x) ∧ m.count x = t := by
  induction k generalizing l with
  | zero => exact ⟨l, hl, hact, hk⟩
  | succ k ih =>
    obtain ⟨hx, hb, hs⟩ := ht (by omega)
    obtain ⟨n, hn⟩ : ∃ n, (runList ω l).1 x = some (n + 2) := by
      refine (woken hx hb l hl fun i hi => hs i (by omega)).resolve_left fun h => ?_
      rw [h] at hact
      simp [actives] at hact
    refine ih (l ++ [x]) ((legalFor_snoc _ _ _ _).2 ⟨hl, (Nat.one_le_cast (α := ℕ∞)).2 hact⟩) ?_
      (by rw [List.count_append, List.count_singleton_self]; omega)
    rw [runList_snoc_fst]
    cases ω.2 x (l.count x) with
    | none =>
      simp only [useInstr, Function.update_self, hn]
      exact Nat.succ_pos _
    | some q =>
      simp only [useInstr]
      rw [Function.update_of_ne (nbr_ne_self x q).symm, Function.update_self, hn]
      exact Nat.succ_pos _

/-- The claimed jump is preceded only by sleeps at a sleeper, apart from the instruction just
before it. -/
lemma before_claimed (j : ℕ) (hj : j < firstK ω x)
    (h : 0 < Nat.nth (fun i => ω.2 x i ≠ none) j) :
    x ≠ 0 ∧ ω.1 x = true ∧
      ∀ i, i + 1 < Nat.nth (fun i => ω.2 x i ≠ none) j → ω.2 x i = none := by
  classical
  have first : j = 0 → ω.2 x 0 ≠ none → False := fun hj0 h0 => by
    rw [hj0, Nat.nth_zero_of_zero h0] at h
    exact lt_irrefl 0 h
  unfold firstK at hj
  by_cases hx : x = 0
  · rw [ite_eq_left hx] at hj
    subst hx
    split_ifs at hj with h0
    · omega
    · exact (first (by omega) h0).elim
  rw [ite_eq_right hx] at hj
  cases hb : ω.1 x
  · simp only [hb, Bool.false_eq_true, ite_false, afterJump, ite_true] at hj
    split_ifs at hj with h0
    · omega
    · exact (first (by omega) h0).elim
  refine ⟨hx, rfl, fun i hi => ?_⟩
  by_contra hne
  have below : ∀ m < Nat.nth (fun i => ω.2 x i ≠ none) 0, ¬ω.2 x m ≠ none := fun m hm => by
    rw [Nat.nth_zero] at hm
    exact Nat.notMem_of_lt_sInf hm
  simp only [hb, ite_true] at hj
  obtain rfl | ⟨rfl, h1⟩ : j = 0 ∨ j = 1 ∧ afterJump ω x 1 ≠ none := by
    split_ifs at hj with h1
    · omega
    · rcases j with _ | _ | j
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, h1⟩
      · omega
  · exact below i (by omega) hne
  have h1' : ω.2 x (Nat.nth (fun i => ω.2 x i ≠ none) 0 + 1) ≠ none := by
    simpa [afterJump] using h1
  have h0 : ω.2 x (Nat.nth (fun i => ω.2 x i ≠ none) 0) ≠ none := by
    rw [Nat.nth_zero]
    exact Nat.sInf_mem (s := {i | ω.2 x i ≠ none}) ⟨_, h1'⟩
  have hc : Nat.count (fun i => ω.2 x i ≠ none) (Nat.nth (fun i => ω.2 x i ≠ none) 0 + 1) = 1 := by
    rw [Nat.count_succ, ite_eq_left h0, Nat.count_iff_forall_not.2 below]
  have h2 := Nat.nth_count (p := fun i => ω.2 x i ≠ none) h1'
  rw [hc] at h2
  exact below i (by omega) hne

end RetainedVisited

open RetainedVisited in
theorem RetainedVisitedPiece_holds : RetainedVisitedPiece := by
  intro d ω _ x hx p ⟨j, hj, hp⟩
  classical
  obtain ⟨l, hl, hact⟩ := hx
  rw [legal_iff_legalFor] at hl
  unfold nthJump at hp
  by_cases hlt : Nat.nth (fun i => ω.2 x i ≠ none) j < l.count x
  · exact visited_of_used hp l hl hlt
  obtain ⟨m, hm, hmact, hc⟩ := topple_until (before_claimed j hj)
    (Nat.nth (fun i => ω.2 x i ≠ none) j - l.count x) l hl hact (by omega)
  have hlast := (legalFor_snoc (fun _ => 1) ω m x).2 ⟨hm, (Nat.one_le_cast (α := ℕ∞)).2 hmact⟩
  refine visited_of_used hp (m ++ [x]) hlast ?_
  rw [List.count_append, List.count_singleton_self, hc]
  exact Nat.lt_succ_self _

end ArwThreshold
