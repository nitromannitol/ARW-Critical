/-
After a stabilizing run a site holds a particle exactly if its last instruction was a sleep.
-/
import ExtremalInterval.Pieces
import ArwDensity.Conservation

namespace ArwExtremal

open ArwDensity ArwMonotonicity

/-- A site holds a sleeper only if its last instruction was a sleep, and after such a sleep it
holds a sleeper or at least two particles. -/
lemma sleep_state (V : Finset (Site 1)) (I : Instrs) (z : Site 1 → ℕ) (l : List (Site 1))
    (hl : Legal 1 V (z, I) l) (x : Site 1) :
    ((runList 1 (z, I) l).1 x = none → asleep I (fun y => l.count y) x = 1) ∧
      (asleep I (fun y => l.count y) x = 1 →
        (runList 1 (z, I) l).1 x = none ∨ 2 ≤ actives ((runList 1 (z, I) l).1 x)) := by
  induction l using List.reverseRecOn generalizing x with
  | nil => exact ⟨fun h => by simp [runList] at h, fun h => by simp [asleep] at h⟩
  | append_singleton l a ih =>
    rw [legal_snoc] at hl
    obtain ⟨hl, -, ha⟩ := hl
    have ih := ih hl
    have hs : (runList 1 (z, I) (l ++ [a])).1
        = useInstr 1 a (I a (l.count a)) (runList 1 (z, I) l).1 := by
      rw [runList_snoc, toppleAt, runList_snd]
    have other : x ≠ a → asleep I (fun y => (l ++ [a]).count y) x
        = asleep I (fun y => l.count y) x := fun hx => by
      have e : (l ++ [a]).count x = l.count x := by simp [Ne.symm hx]
      unfold asleep
      simp only [e]
    have this_site : asleep I (fun y => (l ++ [a]).count y) a
        = if I a (l.count a) = none then 1 else 0 := by
      have e : (l ++ [a]).count a = l.count a + 1 := by simp
      unfold asleep
      simp [e]
    obtain ⟨k, hk, hk0⟩ : ∃ k, (runList 1 (z, I) l).1 a = some k ∧ 0 < k := by
      cases hη : (runList 1 (z, I) l).1 a with
      | none => rw [hη] at ha; simp [actives] at ha
      | some k => rw [hη] at ha; exact ⟨k, rfl, ha⟩
    rw [hs]
    cases hins : I a (l.count a) with
    | none =>
      simp only [useInstr]
      by_cases hx : x = a
      · subst hx
        rw [Function.update_self, this_site, ite_eq_left hins, hk]
        refine ⟨fun _ => rfl, fun _ => ?_⟩
        match k, hk0 with
        | 1, _ => exact Or.inl rfl
        | _ + 2, _ => exact Or.inr (Nat.le_add_left 2 _)
      · rw [Function.update_of_ne hx, other hx]
        exact ih x
    | some p =>
      have hne : nbr a p ≠ a := nbr_ne a p
      simp only [useInstr]
      by_cases hz : x = nbr a p
      · subst hz
        rw [Function.update_self, Function.update_of_ne hne, other hne]
        refine ⟨fun h => ?_, fun h => Or.inr ?_⟩
        · cases hη : (runList 1 (z, I) l).1 (nbr a p) <;> rw [hη] at h <;> cases h
        · rcases (ih _).2 h with h' | h'
          · rw [h']
            exact le_rfl
          · cases hη : (runList 1 (z, I) l).1 (nbr a p) with
            | none => exact le_rfl
            | some m =>
              rw [hη] at h'
              exact Nat.le_succ_of_le h'
      · rw [Function.update_of_ne hz]
        by_cases hx : x = a
        · subst hx
          rw [Function.update_self, this_site, hins]
          exact ⟨fun h => (Option.some_ne_none _ h).elim, fun h => by simp at h⟩
        · rw [Function.update_of_ne hx, other hx]
          exact ih x

theorem pStableQuota_holds : pStableQuota := by
  intro _ V I z l hl hs x hx
  have h := sleep_state V I z l hl x
  have h0 := hs x hx
  cases hη : (runList 1 (z, I) l).1 x with
  | none => rw [h.1 hη]; rfl
  | some k =>
    rw [hη] at h0
    have hk : k = 0 := h0
    subst hk
    have hne : asleep I (fun y => l.count y) x ≠ 1 := fun hc => by
      rcases h.2 hc with h' | h' <;> rw [hη] at h'
      · cases h'
      · exact absurd h' (by simp [actives])
    change 0 = asleep I (fun y => l.count y) x
    unfold asleep at hne ⊢
    split_ifs at hne ⊢
    · exact absurd rfl hne
    · rfl

end ArwExtremal
