import ArwDensity.MissPieces

/-!
The number of instructions used when a finite box of `ℤ^d` is stabilized is that of the finite
network on the box, with the instructions which leave the box sent to the sink.
-/

open MeasureTheory ArwMonotonicity

namespace ArwDensity

variable {d : ℕ}

/-- One instruction of `ℤ^d`, seen on the sites of `V`, is one move of the finite network. -/
lemma useInstr_restrict (V : Finset (Site d)) (v : V) (ins : Instr d)
    (η : Site d → Option ℕ) (ζ : Conf V) (h : ∀ w : V, η w = ζ w) (w : V) :
    useInstr d v ins η w = move v (moveOf V v ins) ζ w := by
  have upd : ∀ (f : Site d → Option ℕ) (g : Conf V), (∀ u : V, f u = g u) →
      ∀ (z : V) (a : Option ℕ) (u : V),
        Function.update f (z : Site d) a u = Function.update g z a u := by
    intro f g hfg z a u
    by_cases hu : u = z
    · subst hu
      simp
    · rw [Function.update_of_ne hu, Function.update_of_ne fun e => hu (Subtype.ext e)]
      exact hfg u
  cases ins with
  | none =>
    simp only [useInstr, moveOf, move, attempt]
    rw [h v]
    exact upd η ζ h v _ w
  | some p =>
    have hl : ∀ u : V,
        Function.update η (v : Site d) (some (actives (η v) - 1)) u = leave ζ v u := by
      intro u
      rw [h v]
      exact upd η ζ h v _ u
    simp only [useInstr, moveOf]
    split_ifs with hn
    · simp only [move, jump]
      have e := hl ⟨nbr (v : Site d) p, hn⟩
      simp only at e
      rw [e]
      exact upd _ _ hl ⟨nbr (v : Site d) p, hn⟩ _ w
    · simp only [move]
      rw [Function.update_of_ne fun e : (w : Site d) = nbr (v : Site d) p => hn (e ▸ w.2)]
      exact hl w

/-- A run of `ℤ^d` through sites of `V` and the run of the finite network agree on `V`. -/
lemma runList_restrict (V : Finset (Site d)) (ω : Stacks d) (l : List V) :
    (∀ w : V, (runList d ω (l.map Subtype.val)).1 w
        = (mrun (boxMoves V ω) (fun v : V => some (ω.1 v)) l).1 w) ∧
      ∀ w : V, (runList d ω (l.map Subtype.val)).2 w
        = (mrun (boxMoves V ω) (fun v : V => some (ω.1 v)) l).2 w := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | append_singleton l v ih =>
    obtain ⟨h1, h2⟩ := ih
    have e1 : runList d ω ((l ++ [v]).map Subtype.val)
        = toppleAt d ω (runList d ω (l.map Subtype.val)) v := by
      simp [runList, List.foldl_append]
    set s := boxMoves V ω with hs
    set η : Conf V := fun v : V => some (ω.1 v) with hη
    have e2 : mrun s η (l ++ [v])
        = (move v (s v ((mrun s η l).2 v)) (mrun s η l).1,
            Function.update (mrun s η l).2 v ((mrun s η l).2 v + 1)) := by
      simp [mrun, List.foldl_append]
    rw [e1, e2]
    refine ⟨fun w => ?_, fun w => ?_⟩
    · simp only [toppleAt]
      rw [h2 v]
      exact useInstr_restrict V v _ _ _ h1 w
    · simp only [toppleAt]
      by_cases hw : w = v
      · subst hw
        rw [Function.update_self, Function.update_self, h2]
      · rw [Function.update_of_ne hw, Function.update_of_ne fun e => hw (Subtype.ext e)]
        exact h2 w

lemma legal_map_val (V : Finset (Site d)) (ω : Stacks d) (l : List V) :
    Legal d V ω (l.map Subtype.val) ↔
      MLegal (boxMoves V ω) (fun v : V => some (ω.1 v)) l := by
  have key : ∀ (k : ℕ) (h : k < l.length),
      (runList d ω ((l.map Subtype.val).take k)).1 (l[k] : Site d)
        = (mrun (boxMoves V ω) (fun v : V => some (ω.1 v)) (l.take k)).1 l[k] := by
    intro k h
    rw [← List.map_take]
    exact (runList_restrict V ω (l.take k)).1 l[k]
  constructor
  · intro hl k hk
    have := (hl k (by simpa using hk)).2
    rw [List.getElem_map, key k hk] at this
    exact this
  · intro hl k hk
    have hk' : k < l.length := by simpa using hk
    rw [List.getElem_map]
    refine ⟨l[k].2, ?_⟩
    rw [key k hk']
    exact hl k hk'

lemma exists_map_val (V : Finset (Site d)) (l : List (Site d)) (h : ∀ y ∈ l, y ∈ V) :
    ∃ l' : List V, l'.map Subtype.val = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    obtain ⟨l', hl'⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨⟨a, h a List.mem_cons_self⟩ :: l', by simp [hl']⟩

lemma count_map_val (V : Finset (Site d)) (x : V) (l : List V) :
    (l.map Subtype.val).count (x : Site d)
      = @List.count V (@instBEqOfDecidableEq V inferInstance) x l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.count_cons, ih]
    by_cases h : a = x
    · subst h
      simp
    · have h' : (a : Site d) ≠ (x : Site d) := fun e => h (Subtype.ext e)
      simp [h, h']

theorem boxOdo_holds : BoxOdo := by
  intro d V ω x
  unfold odoV modo
  refine le_antisymm (iSup₂_le fun l hl => ?_) (iSup₂_le fun l hl => ?_)
  · have hmem : ∀ y ∈ l, y ∈ V := fun y hy => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
      exact (hl k hk).1
    obtain ⟨l', rfl⟩ := exists_map_val V l hmem
    rw [count_map_val V x l']
    exact le_iSup₂_of_le l' ((legal_map_val V ω l').1 hl) le_rfl
  · rw [← count_map_val V x l]
    exact le_iSup₂_of_le (l.map Subtype.val) ((legal_map_val V ω l).2 hl) le_rfl

end ArwDensity
