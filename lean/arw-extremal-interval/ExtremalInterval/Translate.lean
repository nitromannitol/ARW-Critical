/-
Translating the interval, the input and the stacks does not change which sites are visited.
-/
import ExtremalInterval.Pieces

namespace ArwExtremal

open ArwDensity ArwMonotonicity

private lemma nbr_add (x v : Site 1) (p : Fin 1 × Bool) : nbr (x + v) p = nbr x p + v := by
  funext k
  obtain rfl : k = p.1 := Subsingleton.elim _ _
  simp only [nbr, Function.update_self, Pi.add_apply]
  ring

private lemma update_add {α : Type*} {f g : Site 1 → α} {v : Site 1} (h : ∀ y, g (y + v) = f y)
    (x : Site 1) (a : α) (y : Site 1) :
    Function.update g (x + v) a (y + v) = Function.update f x a y := by
  by_cases hy : y = x
  · subst hy
    simp
  · rw [Function.update_of_ne hy, Function.update_of_ne (fun e => hy (add_right_cancel e)), h]

/-- The run of the translated data is the translate of the run. -/
private lemma run_add (m : ℤ) (I : Instrs) (z : Site 1 → ℕ) (l : List (Site 1)) :
    ∀ x, (runList 1 (fun y => z (y - site m), I) (l.map (· + site m))).1 (x + site m)
        = (runList 1 (z, shiftI m I) l).1 x ∧
      (runList 1 (fun y => z (y - site m), I) (l.map (· + site m))).2 (x + site m)
        = (runList 1 (z, shiftI m I) l).2 x := by
  induction l using List.reverseRecOn with
  | nil =>
    intro x
    simp [runList]
  | append_singleton l a ih =>
    have h1 := fun y => (ih y).1
    have h2 := fun y => (ih y).2
    have hsn : ∀ (ω : Stacks 1) (l' : List (Site 1)) (b : Site 1),
        runList 1 ω (l' ++ [b]) = toppleAt 1 ω (runList 1 ω l') b := fun ω l' b => by
      simp [runList, List.foldl_append]
    have hI : ∀ i, I (a + site m) i = shiftI m I a i := fun i => rfl
    intro x
    rw [List.map_append, List.map_singleton, hsn, hsn]
    refine ⟨?_, ?_⟩
    · simp only [toppleAt, h2 a, hI]
      cases shiftI m I a ((runList 1 (z, shiftI m I) l).2 a) with
      | none =>
        simp only [useInstr, h1 a]
        exact update_add h1 _ _ _
      | some p =>
        simp only [useInstr, nbr_add, h1 a]
        have hu := update_add h1 a (some (actives ((runList 1 (z, shiftI m I) l).1 a) - 1))
        rw [hu (nbr a p)]
        exact update_add hu _ _ _
    · exact update_add h2 _ _ _ |>.trans (by simp [toppleAt, h2 a])

private lemma legal_add (V : Finset (Site 1)) (m : ℤ) (I : Instrs) (z : Site 1 → ℕ)
    (l : List (Site 1)) :
    Legal 1 (shift 1 (site m) V) (fun y => z (y - site m), I) (l.map (· + site m))
      ↔ Legal 1 V (z, shiftI m I) l := by
  have hmem : ∀ x : Site 1, x + site m ∈ shift 1 (site m) V ↔ x ∈ V := fun x => by
    simp [shift]
  have key : ∀ (k : ℕ) (h : k < l.length),
      actives ((runList 1 (fun y => z (y - site m), I)
          ((l.map (· + site m)).take k)).1 (l[k] + site m))
        = actives ((runList 1 (z, shiftI m I) (l.take k)).1 l[k]) := fun k h => by
    rw [← List.map_take, (run_add m I z _ _).1]
  constructor
  · intro H k hk
    have := H k (by simpa using hk)
    rw [List.getElem_map, hmem, key k hk] at this
    exact this
  · intro H k hk
    rw [List.length_map] at hk
    rw [List.getElem_map, hmem, key k hk]
    exact H k hk

/-- Translation of an interval, of its input and of the stacks. -/
theorem pTranslate_holds : pTranslate := by
  intro n m I z x
  constructor
  · rintro ⟨l, hl, ha⟩
    refine ⟨l.map (· + site m), (legal_add _ _ _ _ _).2 hl, ?_⟩
    rwa [(run_add m I z l x).1]
  · rintro ⟨l, hl, ha⟩
    have e : (l.map (· - site m)).map (· + site m) = l := by
      simp [Function.comp_def]
    refine ⟨l.map (· - site m), (legal_add _ _ _ _ _).1 (by rwa [e]), ?_⟩
    rwa [← (run_add m I z _ x).1, e]

end ArwExtremal
