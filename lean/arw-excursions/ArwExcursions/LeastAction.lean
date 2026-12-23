/-
Least action on `ℤ^d` (l.121-126 of the text): a legal list after which no site has an active particle contains
every site as often as the odometer says.

One inequality is the definition of the odometer. For the other, both lists are read on a finite box, as lists of
the finite network on it, and the stable list is compared with every legal one by moving its sites to the front one
at a time (`odoExchange_holds`).
-/
import ArwExcursions.Root

open MeasureTheory ArwMonotonicity ArwDensity ArwPoint
open scoped Topology NNReal ENNReal

namespace ArwExcursions

/-- In a finite network, a legal list after which nothing is active counts the uses at every site. -/
lemma modo_eq_count_of_stable {V : Type} [Fintype V] [DecidableEq V] (s : MStacks V) (η : Conf V)
    (l : List V) (hl : MLegal s η l) (hst : ∀ v, actives ((mrun s η l).1 v) = 0) (x : V) :
    modo s η x = (l.count x : ℕ∞) := by
  induction l generalizing s η with
  | nil =>
    refine le_antisymm (iSup₂_le fun m hm => ?_) (le_of_eq_of_le (by simp) zero_le)
    cases m with
    | nil => simp
    | cons a m =>
      have ha := ((mlegal_cons s η a m).1 hm).1
      have h0 : actives (η a) = 0 := hst a
      omega
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := (mlegal_cons s η a l).1 hl
    have hst' : ∀ v, actives ((mrun (shiftAt a s) (move a (s a 0) η) l).1 v) = 0 := by
      intro v
      have := hst v
      rwa [mrun_cons] at this
    rw [odoExchange_holds V s η a x ha, ih (shiftAt a s) (move a (s a 0) η) hl' hst', List.count_cons]
    by_cases h : x = a
    · subst h
      simp
    · have h' : a ≠ x := fun e => h e.symm
      simp [h, h']

theorem leastAction_holds : LeastActionStatement := by
  intro d ω V l hl hst x
  refine le_antisymm ?_ ?_
  · unfold odometer
    refine iSup_le fun W => ?_
    unfold odoV
    refine iSup₂_le fun l' hl' => ?_
    set U : Finset (Site d) := insert x (V ∪ W) with hU
    have hVU : V ⊆ U := fun y hy => Finset.mem_insert_of_mem (Finset.mem_union_left _ hy)
    have hWU : W ⊆ U := fun y hy => Finset.mem_insert_of_mem (Finset.mem_union_right _ hy)
    have hxU : x ∈ U := Finset.mem_insert_self _ _
    have h1 : Legal d U ω l := hl.mono hVU
    have h2 : Legal d U ω l' := hl'.mono hWU
    obtain ⟨l₀, hl₀⟩ := exists_map_val U l fun y hy => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
      exact (h1 k hk).1
    have hm : MLegal (boxMoves U ω) (fun v : U => some (ω.1 v)) l₀ :=
      (legal_map_val U ω l₀).1 (hl₀.symm ▸ h1)
    have hmst : ∀ v : U,
        actives ((mrun (boxMoves U ω) (fun v : U => some (ω.1 v)) l₀).1 v) = 0 := by
      intro v
      rw [← (runList_restrict U ω l₀).1 v, hl₀]
      exact hst v
    have h3 : odoV d U ω x = (l.count x : ℕ∞) := by
      have hb := boxOdo_holds d U ω ⟨x, hxU⟩
      rw [modo_eq_count_of_stable _ _ l₀ hm hmst, ← count_map_val U ⟨x, hxU⟩ l₀, hl₀] at hb
      exact hb
    exact h3 ▸ le_iSup₂_of_le l' h2 le_rfl
  · unfold odometer odoV
    exact le_iSup_of_le V (le_iSup₂_of_le l hl le_rfl)

end ArwExcursions
