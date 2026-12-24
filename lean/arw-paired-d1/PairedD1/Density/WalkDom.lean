/-
`WalkDom` (l.307): departures of the stabilization and of the filling are at most those of the
walks.

A toppling of the sandpile is two turns of the walk at the same site: the states agree after each
pair, and both turns are legal since the site held two particles. A filling list is already a legal
list of the walk.
-/
import PairedD1.Density.FillSplit
import PairedD1.Density.Statements
import ArwDensity.Conservation

open MeasureTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint

namespace ArwPaired

private lemma WalkDom_twice_snoc (l : List (Site 1)) (b : Site 1) :
    FillSplit_twice (l ++ [b]) = (FillSplit_twice l ++ [b]) ++ [b] := by
  simp [FillSplit_twice, List.flatMap_append]

private lemma WalkDom_count (l : List (Site 1)) (z : Site 1) :
    (FillSplit_twice l).count z = 2 * l.count z := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [WalkDom_twice_snoc]
    simp only [List.count_append, ih]
    omega

private lemma WalkDom_sRun_snd (ω : SStacks 1) (l : List (Site 1)) (z : Site 1) :
    (sRun 1 ω l).2 z = 2 * l.count z := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [FillSplit_sRun_snoc, List.count_append, List.count_singleton]
    by_cases h : z = b
    · subst h
      simp [sTopple, ih]
      omega
    · simp [sTopple, Function.update_of_ne h, ih, Ne.symm h]

private lemma WalkDom_state (ω : SStacks 1) (l : List (Site 1)) :
    (runList 1 (ω.1, fun y k => some (ω.2 y k)) (FillSplit_twice l)).1
      = fun z => some ((sRun 1 ω l).1 z) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [WalkDom_twice_snoc, runList_snoc, runList_snoc, FillSplit_sRun_snoc]
    dsimp only [toppleAt]
    simp only [Function.update_self]
    rw [runList_snd, ih, WalkDom_count, FillSplit_turn, FillSplit_turn]
    dsimp only [sTopple]
    rw [WalkDom_sRun_snd]
    have h1 : b ≠ nbr b (ω.2 b (2 * l.count b)) := (nbr_ne b _).symm
    have h2 : (sRun 1 ω l).1 b - 1 - 1 = (sRun 1 ω l).1 b - 2 := by omega
    funext z
    congr 1
    set a := nbr b (ω.2 b (2 * l.count b)) with ha
    set c := nbr b (ω.2 b (2 * l.count b + 1)) with hc
    set η := (sRun 1 ω l).1 with hη
    have h3 : c ≠ b := nbr_ne b _
    have e : Function.update (Function.update (Function.update η b (η b - 1)) a
          (Function.update η b (η b - 1) a + 1)) b
          (Function.update (Function.update η b (η b - 1)) a
            (Function.update η b (η b - 1) a + 1) b - 1)
        = Function.update (Function.update η b (η b - 2)) a
            (Function.update η b (η b - 2) a + 1) := by
      have h4 : a ≠ b := h1.symm
      funext w
      by_cases hwb : w = b
      · subst hwb
        simp [Function.update_of_ne h1, h2]
      · by_cases hwa : w = a
        · subst hwa
          simp [Function.update_of_ne h4]
        · simp [Function.update_of_ne hwb, Function.update_of_ne hwa]
    rw [e]

private lemma WalkDom_legal (V : Finset (Site 1)) (ω : SStacks 1) (l : List (Site 1))
    (hl : SLegal 1 V ω l) : Legal 1 V (ω.1, fun y k => some (ω.2 y k)) (FillSplit_twice l) := by
  induction l using List.reverseRecOn with
  | nil =>
    intro k hk
    simp [FillSplit_twice] at hk
  | append_singleton l b ih =>
    have hpre : SLegal 1 V ω l := fun k hk => by
      have := hl k (by rw [List.length_append]; omega)
      rwa [List.getElem_append_left hk, List.take_append_of_le_length hk.le] at this
    have hlast : b ∈ V ∧ 2 ≤ (sRun 1 ω l).1 b := by
      have := hl l.length (by simp)
      simpa using this
    have h1 : 0 < actives ((runList 1 (ω.1, fun y k => some (ω.2 y k)) (FillSplit_twice l)).1 b) := by
      rw [WalkDom_state]
      exact lt_of_lt_of_le two_pos hlast.2
    rw [WalkDom_twice_snoc, legal_snoc, legal_snoc]
    refine ⟨⟨ih hpre, hlast.1, h1⟩, hlast.1, ?_⟩
    rw [runList_snoc]
    dsimp only [toppleAt]
    rw [runList_snd, WalkDom_state, FillSplit_turn]
    have h2 : b ≠ nbr b (ω.2 b ((FillSplit_twice l).count b)) := (nbr_ne b _).symm
    have h3 := hlast.2
    simp only [actives, Option.getD_some, Function.update_of_ne h2, Function.update_self]
    omega

theorem WalkDom_holds : WalkDom := by
  intro V ω x
  constructor
  · refine iSup₂_le fun l hl => ?_
    refine le_iSup₂_of_le (FillSplit_twice l) (WalkDom_legal V ω l hl) ?_
    rw [WalkDom_count]
    push_cast
    exact le_rfl
  · refine iSup₂_le fun l hl => ?_
    exact le_iSup₂_of_le l
      (fun k hk => ⟨(hl k hk).1, lt_of_lt_of_le two_pos (hl k hk).2⟩) le_rfl

end ArwPaired

#print axioms ArwPaired.WalkDom_holds
