import ArwDensity.MissPieces

/-
An active site of a finite network may be used first: this leaves the number of instructions used
at every site unchanged.

A legal list which contains the site `z` stays legal when its first use of `z` is moved to the
front, since uses at other sites do not take the activity of `z` away and two uses at distinct
active sites commute. A legal list which does not contain `z` stays legal with `z` in front.
-/

open ArwMonotonicity

namespace ArwDensity

variable {V : Type} [DecidableEq V]

/-! ### Legal lists, one use at a time -/

lemma shiftAt_apply (z : V) (s : MStacks V) (i : V) (k : ℕ) :
    shiftAt z s i k = s i (k + (Pi.single z 1 : V → ℕ) i) := by
  unfold shiftAt
  by_cases h : i = z
  · subst h; simp
  · simp [h]

lemma shiftAt_of_ne {z i : V} (h : i ≠ z) (s : MStacks V) : shiftAt z s i = s i := by
  simp [shiftAt, h]

lemma foldl_shiftAt (s : MStacks V) (a : V) (l : List V) (η : Conf V) (c : V → ℕ) :
    l.foldl (fun (t : Conf V × (V → ℕ)) i => (move i (s i (t.2 i)) t.1, Function.update t.2 i (t.2 i + 1)))
        (η, c + Pi.single a 1) =
      ((l.foldl (fun (t : Conf V × (V → ℕ)) i => (move i (shiftAt a s i (t.2 i)) t.1,
          Function.update t.2 i (t.2 i + 1))) (η, c)).1,
        (l.foldl (fun (t : Conf V × (V → ℕ)) i => (move i (shiftAt a s i (t.2 i)) t.1,
          Function.update t.2 i (t.2 i + 1))) (η, c)).2 + Pi.single a 1) := by
  induction l generalizing η c with
  | nil => rfl
  | cons b l ih =>
    have e : Function.update (c + (Pi.single a 1 : V → ℕ)) b
          ((c + (Pi.single a 1 : V → ℕ)) b + 1) =
        Function.update c b (c b + 1) + Pi.single a 1 := by
      funext i
      by_cases h : i = b
      · subst h
        simp only [Function.update_self, Pi.add_apply]
        omega
      · simp only [Function.update_of_ne h, Pi.add_apply]
    simp only [List.foldl_cons]
    rw [e, shiftAt_apply a s b (c b), Pi.add_apply]
    exact ih _ _

lemma mrun_cons (s : MStacks V) (η : Conf V) (a : V) (l : List V) :
    mrun s η (a :: l) =
      ((mrun (shiftAt a s) (move a (s a 0) η) l).1,
        (mrun (shiftAt a s) (move a (s a 0) η) l).2 + Pi.single a 1) := by
  have e : Function.update (fun _ : V => (0 : ℕ)) a (0 + 1) =
      (fun _ => 0) + Pi.single a 1 := by
    funext i
    by_cases h : i = a
    · subst h; simp
    · simp [h]
  unfold mrun
  rw [List.foldl_cons]
  dsimp only
  rw [e]
  exact foldl_shiftAt s a l _ _

lemma mlegal_nil (s : MStacks V) (η : Conf V) : MLegal s η [] := fun k h => by
  simp at h

lemma mlegal_cons (s : MStacks V) (η : Conf V) (a : V) (l : List V) :
    MLegal s η (a :: l) ↔
      0 < actives (η a) ∧ MLegal (shiftAt a s) (move a (s a 0) η) l := by
  constructor
  · intro h
    refine ⟨h 0 (by simp), fun k hk => ?_⟩
    have := h (k + 1) (by simpa using hk)
    simpa only [List.take_succ_cons, List.getElem_cons_succ, mrun_cons] using this
  · rintro ⟨ha, h⟩ k hk
    cases k with
    | zero => exact ha
    | succ k =>
      have := h k (by simpa using hk)
      simpa only [List.take_succ_cons, List.getElem_cons_succ, mrun_cons] using this

/-- The unused instructions and the state after one use of `a`. -/
def after (p : MStacks V × Conf V) (a : V) : MStacks V × Conf V :=
  (shiftAt a p.1, move a (p.1 a 0) p.2)

lemma mlegal_append (s : MStacks V) (η : Conf V) (l m : List V) :
    MLegal s η (l ++ m) ↔
      MLegal s η l ∧ MLegal (l.foldl after (s, η)).1 (l.foldl after (s, η)).2 m := by
  induction l generalizing s η with
  | nil => simp [mlegal_nil]
  | cons a l ih =>
    simp only [List.cons_append, mlegal_cons, List.foldl_cons, after, ih, and_assoc]

/-! ### Two uses at distinct active sites -/

variable [Fintype V]

lemma after_comm {a z : V} (h : a ≠ z) (p : MStacks V × Conf V)
    (ha : 0 < actives (p.2 a)) (hz : 0 < actives (p.2 z)) :
    after (after p z) a = after (after p a) z := by
  unfold after
  refine Prod.ext ?_ ?_
  · funext i k
    simp only [shiftAt_apply]
    rw [add_right_comm]
  · simp only [shiftAt_of_ne h, shiftAt_of_ne h.symm]
    exact move_comm h ha hz _ _

/-- A list which does not use `z` stays legal after a use of `z`, and the two operations
commute. -/
lemma mlegal_after {z : V} (l : List V) (hzl : z ∉ l) (p : MStacks V × Conf V)
    (hz : 0 < actives (p.2 z)) (hl : MLegal p.1 p.2 l) :
    MLegal (after p z).1 (after p z).2 l ∧
      l.foldl after (after p z) = after (l.foldl after p) z := by
  induction l generalizing p with
  | nil => exact ⟨mlegal_nil _ _, rfl⟩
  | cons a l ih =>
    rw [List.mem_cons, not_or] at hzl
    have haz : a ≠ z := Ne.symm hzl.1
    rw [mlegal_cons] at hl
    have hz' : 0 < actives ((after p a).2 z) := active_move hzl.1 hz _
    have ha' : 0 < actives ((after p z).2 a) := active_move haz hl.1 _
    obtain ⟨h1, h2⟩ := ih hzl.2 (after p a) hz' hl.2
    have hc := after_comm haz p hl.1 hz
    refine ⟨?_, ?_⟩
    · rw [mlegal_cons]
      refine ⟨ha', ?_⟩
      change MLegal (after (after p z) a).1 (after (after p z) a).2 l
      rw [hc]; exact h1
    · rw [List.foldl_cons, List.foldl_cons, hc]
      exact h2

/-! ### The exchange -/

theorem odoExchange_holds : OdoExchange := by
  intro V _ _ s η z x hz
  apply le_antisymm
  · refine iSup₂_le fun l hl => ?_
    by_cases hzl : z ∈ l
    · obtain ⟨p, q, rfl, hzp⟩ := List.eq_append_cons_of_mem hzl
      rw [mlegal_append, mlegal_cons] at hl
      obtain ⟨hp, -, hq⟩ := hl
      obtain ⟨h1, h2⟩ := mlegal_after p hzp (s, η) hz hp
      have hpq : MLegal (shiftAt z s) (move z (s z 0) η) (p ++ q) := by
        rw [mlegal_append]
        refine ⟨h1, ?_⟩
        change MLegal ((p.foldl after (after (s, η) z))).1 ((p.foldl after (after (s, η) z))).2 q
        rw [h2]; exact hq
      have hc : (p ++ z :: q).count x = (p ++ q).count x + (if x = z then 1 else 0) := by
        rw [List.perm_middle.count_eq, List.count_cons]
        simp only [beq_iff_eq, @eq_comm _ z x]
      rw [hc]
      push_cast
      gcongr
      exact le_iSup₂ (f := fun (l : List V) (_ : MLegal (shiftAt z s) (move z (s z 0) η) l) =>
        (l.count x : ℕ∞)) (p ++ q) hpq
    · have h1 := (mlegal_after l hzl (s, η) hz hl).1
      exact le_add_right (le_iSup₂ (f := fun (l : List V)
        (_ : MLegal (shiftAt z s) (move z (s z 0) η) l) => (l.count x : ℕ∞)) l h1)
  · have : Nonempty {l : List V // MLegal (shiftAt z s) (move z (s z 0) η) l} :=
      ⟨⟨[], mlegal_nil _ _⟩⟩
    unfold modo
    rw [iSup_subtype', ENat.iSup_add]
    refine iSup_le fun ⟨l, hl⟩ => ?_
    have hzl : MLegal s η (z :: l) := (mlegal_cons s η z l).2 ⟨hz, hl⟩
    refine le_iSup₂_of_le (z :: l) hzl (le_of_eq ?_)
    rw [List.count_cons]
    simp only [beq_iff_eq, @eq_comm _ z x]
    push_cast
    rfl

end ArwDensity
