/-
`OdoFinite` (l.268): walks leave every finite set.

Almost surely finiteness for one finite set, one input on it and one of its sites is the first half
of `WalkMgf1` at `θ = 0`. There are countably many such triples, and the walk odometer of `V` only
depends on the input on `V`.
-/
import PairedD1.Density.Statements
import PairedD1.Density.WalkMgf1

open MeasureTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint

namespace ArwPaired

/-- The state at `z` after a list only depends on the input at `z`. -/
private lemma OdoFinite_local (ν ν' : Site 1 → ℕ) (s : Site 1 → ℕ → Instr 1)
    (l : List (Site 1)) (z : Site 1) (h : ν z = ν' z) :
    (runList 1 (ν, s) l).1 z = (runList 1 (ν', s) l).1 z := by
  induction l using List.reverseRecOn generalizing z with
  | nil =>
    show some (ν z) = some (ν' z)
    rw [h]
  | append_singleton l a ih =>
    rw [runList_snoc, runList_snoc]
    dsimp only [toppleAt]
    rw [runList_snd, runList_snd]
    have hz := ih z h
    cases s a (l.count a) with
    | none =>
      simp only [useInstr, Function.update_apply]
      split_ifs with h1
      · subst h1
        rw [hz]
      · exact hz
    | some p =>
      have key : ∀ w : Site 1, (runList 1 (ν, s) l).1 w = (runList 1 (ν', s) l).1 w →
          Function.update (runList 1 (ν, s) l).1 a
              (some (actives ((runList 1 (ν, s) l).1 a) - 1)) w
            = Function.update (runList 1 (ν', s) l).1 a
              (some (actives ((runList 1 (ν', s) l).1 a) - 1)) w := by
        intro w hw
        simp only [Function.update_apply]
        split_ifs with h1
        · subst h1
          rw [hw]
        · exact hw
      simp only [useInstr]
      by_cases h1 : z = nbr a p
      · subst h1
        rw [Function.update_self, Function.update_self, key _ hz]
      · rw [Function.update_of_ne h1, Function.update_of_ne h1]
        exact key z hz

private lemma OdoFinite_congr (V : Finset (Site 1)) (ν ν' : Site 1 → ℕ)
    (h : ∀ y ∈ V, ν y = ν' y) (a : Site 1 → ℕ → Fin 1 × Bool) (x : Site 1) :
    walkOdo 1 V ν a x ≤ walkOdo 1 V ν' a x := by
  refine iSup₂_le fun l hl => le_iSup₂_of_le l (fun k hk => ?_) le_rfl
  obtain ⟨hmem, hact⟩ := hl k hk
  refine ⟨hmem, ?_⟩
  rwa [OdoFinite_local ν' ν _ (l.take k) l[k] (h _ hmem).symm]

private lemma OdoFinite_outside (V : Finset (Site 1)) (ν : Site 1 → ℕ)
    (a : Site 1 → ℕ → Fin 1 × Bool) (x : Site 1) (hx : x ∉ V) : walkOdo 1 V ν a x = 0 := by
  refine le_antisymm (iSup₂_le fun l hl => ?_) zero_le
  have : x ∉ l := fun h => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
    exact hx (hl k hk).1
  simp [List.count_eq_zero_of_not_mem this]

theorem OdoFinite_holds : OdoFinite := by
  classical
  unfold OdoFinite
  have key : ∀ (V : Finset (Site 1)) (h : V → ℕ) (j : V), ∀ᵐ a ∂arrowMeasure 1,
      walkOdo 1 V (fun y => if hy : y ∈ V then h ⟨y, hy⟩ else 0) a j ≠ ⊤ := fun V h j =>
    (WalkMgf1_holds V _ j 0 (by simp)).1
  have all := ae_all_iff.2 fun V => ae_all_iff.2 fun h => ae_all_iff.2 (key V h)
  filter_upwards [all] with a ha V ν x
  by_cases hx : x ∈ V
  · refine ne_top_of_le_ne_top (ha V (fun y => ν y) ⟨x, hx⟩) ?_
    exact OdoFinite_congr V _ _ (fun y hy => by simp [hy]) a x
  · rw [OdoFinite_outside V ν a x hx]
    exact ENat.zero_ne_top

end ArwPaired

#print axioms ArwPaired.OdoFinite_holds
