/-
A run of topplings reads only the instructions and coins below the final counts, so two
environments with the same sleeper bits which agree there stabilize by the same list, with the same
state, counts and visited sets.
-/
import HighDimSeeded.Lower.Cuts.Redirect
import HighDimSeeded.Proofs.LeastW

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-- The counts of a run are the numbers of topplings. -/
lemma runListK_count (α : Torus d n →₀ ℕ) (κ : KEnvV (Torus d n) d) (l : List (Torus d n))
    (x : Torus d n) : (runListK tstep α κ l).2 x = l.count x := by
  induction l using List.reverseRecOn generalizing x with
  | nil => rfl
  | append_singleton l y ih =>
    have e : runListK tstep α κ (l ++ [y]) = toppleK tstep κ (runListK tstep α κ l) y := by
      simp [runListK, List.foldl_append]
    rw [e]
    simp only [toppleK, Function.update_apply, List.count_append, List.count_singleton, ih]
    by_cases h : x = y
    · subst h
      simp
    · rw [ite_eq_right h, ite_eq_right (by simpa using Ne.symm h), add_zero]

/-- A list with no more topplings than `m` runs in the same way on both environments. -/
lemma runListK_below (α : Torus d n →₀ ℕ) {κ κ' : KEnvV (Torus d n) d} {m : Torus d n → ℕ}
    (h1 : κ'.1.1 = κ.1.1) (h2 : AgreeBelow m (insOf κ) (insOf κ')) (l : List (Torus d n))
    (hl : ∀ x, l.count x ≤ m x) : runListK tstep α κ' l = runListK tstep α κ l := by
  induction l using List.reverseRecOn with
  | nil => simp [runListK, h1]
  | append_singleton l y ih =>
    have e : ∀ κ : KEnvV (Torus d n) d,
        runListK tstep α κ (l ++ [y]) = toppleK tstep κ (runListK tstep α κ l) y := by
      intro κ
      simp [runListK, List.foldl_append]
    have hl' : ∀ x, l.count x ≤ m x := fun x =>
      le_trans ((List.sublist_append_left l [y]).count_le x) (hl x)
    have hy : l.count y < m y := by
      have := hl y
      rw [List.count_append, List.count_singleton_self] at this
      omega
    rw [e, e, ih hl']
    have h := h2 y ((runListK tstep α κ l).2 y) (by rwa [runListK_count])
    simp only [insOf] at h
    simp only [toppleK, h.1, h.2]

/-- If `κ` is stabilized by some list and `κ'` agrees with `κ` below the final counts, then `κ'`
has the same weak stabilization. -/
lemma holdT_below (α : Torus d n →₀ ℕ) (S : Finset (Torus d n)) {κ κ' : KEnvV (Torus d n) d}
    (hex : ∃ l, LegalW tstep Set.univ ↑S α κ l ∧ StableW tstep Set.univ ↑S α κ l)
    (h1 : κ'.1.1 = κ.1.1) (h2 : AgreeBelow (holdT α S κ).2 (insOf κ) (insOf κ')) :
    (∃ l, LegalW tstep Set.univ ↑S α κ' l ∧ StableW tstep Set.univ ↑S α κ' l) ∧
      holdT α S κ' = holdT α S κ ∧ ∀ x, κ' ∈ visT α S x ↔ κ ∈ visT α S x := by
  obtain ⟨l, hl, hs⟩ := hex
  have hW := LeastWStmt_holds (Torus d n) d tstep Set.univ ↑S α
  have e : holdT α S κ = runListK tstep α κ l := (hW κ l hl hs).2.1
  have key : ∀ l' : List (Torus d n), l'.Sublist l →
      runListK tstep α κ' l' = runListK tstep α κ l' := by
    intro l' h
    refine runListK_below α h1 h2 l' fun x => ?_
    rw [e, runListK_count]
    exact h.count_le x
  have hl' : LegalW tstep Set.univ ↑S α κ' l := by
    intro k hk
    rw [key _ (List.take_sublist k l)]
    exact hl k hk
  have hs' : StableW tstep Set.univ ↑S α κ' l := by
    intro x hx
    rw [key l (List.Sublist.refl l)]
    exact hs x hx
  refine ⟨⟨l, hl', hs'⟩, ?_, fun x => ?_⟩
  · rw [e, ← key l (List.Sublist.refl l)]
    exact (hW κ' l hl' hs').2.1
  · change x ∈ VisitedW tstep Set.univ ↑S α κ' ↔ x ∈ VisitedW tstep Set.univ ↑S α κ
    rw [(hW κ' l hl' hs').2.2 x, (hW κ l hl hs).2.2 x]
    simp only [key _ (List.take_sublist _ l)]

end ArwHighDim.Seeded.Lower.LowerCut
