import Threshold.Pieces

/-
Lists of topplings: one more toppling, the counters, legality of a list which is continued, and
the number of particles at a site.
-/

open ArwMonotonicity ArwDensity

namespace ArwThreshold

variable {d : ℕ} {ω : Env d} {th th' : Site d → ℕ∞} {l m : List (Site d)}

/-! ### One more toppling -/

@[simp] lemma runList_nil (ω : Env d) : runList ω [] = (initState ω.1, fun _ => 0) := rfl

lemma runList_snoc (ω : Env d) (l : List (Site d)) (a : Site d) :
    runList ω (l ++ [a]) = toppleAt d (stk ω) (runList ω l) a := by
  simp [runList, List.foldl_append]

lemma runList_append (ω : Env d) (l m : List (Site d)) :
    runList ω (l ++ m) = m.foldl (toppleAt d (stk ω)) (runList ω l) := by
  simp [runList, List.foldl_append]

lemma runList_snd (ω : Env d) (l : List (Site d)) (z : Site d) :
    (runList ω l).2 z = l.count z := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [runList_snoc, List.count_append, List.count_singleton]
    by_cases h : z = a
    · subst h; simp [toppleAt, ih]
    · simp [toppleAt, Function.update_of_ne h, ih, Ne.symm h]

lemma runList_snoc_fst (ω : Env d) (l : List (Site d)) (a : Site d) :
    (runList ω (l ++ [a])).1 = useInstr d a (ω.2 a (l.count a)) (runList ω l).1 := by
  rw [runList_snoc, toppleAt, runList_snd]
  rfl

/-! ### Legal lists -/

lemma legalFor_nil (th : Site d → ℕ∞) (ω : Env d) : LegalFor th ω [] := fun k h => by
  simp at h

lemma legalFor_append :
    LegalFor th ω (l ++ m) ↔ LegalFor th ω l ∧
      ∀ (k : ℕ) (h : k < m.length),
        th m[k] ≤ (actives ((runList ω (l ++ m.take k)).1 m[k]) : ℕ∞) := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have := h k (by rw [List.length_append]; omega)
      rwa [List.getElem_append_left hk, List.take_append_of_le_length hk.le] at this
    · have := h (l.length + k) (by rw [List.length_append]; omega)
      simpa only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.take_length_add_append] using this
  · rintro ⟨h1, h2⟩ k hk
    rcases lt_or_ge k l.length with h | h
    · rw [List.getElem_append_left h, List.take_append_of_le_length h.le]
      exact h1 k h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      have hj : j < m.length := by rw [List.length_append] at hk; omega
      simpa only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.take_length_add_append] using h2 j hj

lemma legalFor_snoc (th : Site d → ℕ∞) (ω : Env d) (l : List (Site d)) (a : Site d) :
    LegalFor th ω (l ++ [a]) ↔
      LegalFor th ω l ∧ th a ≤ (actives ((runList ω l).1 a) : ℕ∞) := by
  rw [legalFor_append]
  refine and_congr_right fun _ => ⟨fun h => by simpa using h 0 (by simp), fun h k hk => ?_⟩
  obtain rfl : k = 0 := by simpa using hk
  simpa using h

lemma LegalFor.of_append (h : LegalFor th ω (l ++ m)) : LegalFor th ω l :=
  (legalFor_append.1 h).1

lemma LegalFor.anti (hth : ∀ x, th' x ≤ th x) (h : LegalFor th ω l) : LegalFor th' ω l :=
  fun k hk => (hth _).trans (h k hk)

lemma legal_iff_legalFor : Legal ω l ↔ LegalFor (fun _ => 1) ω l :=
  forall₂_congr fun _ _ => (Nat.one_le_cast (α := ℕ∞)).symm

/-! ### The number of particles at a site -/

lemma nbr_ne_self (x : Site d) (p : Fin d × Bool) : nbr x p ≠ x := by
  intro h
  have := congrFun h p.1
  simp only [nbr, Function.update_self] at this
  split at this <;> omega

/-- The step back from a neighbour. -/
lemma nbr_nbr_not (x : Site d) (p : Fin d × Bool) : nbr (nbr x p) (p.1, !p.2) = x := by
  rcases p with ⟨i, b⟩
  simp only [nbr, Function.update_self, Function.update_idem]
  rw [Function.update_eq_self_iff]
  cases b <;> simp

/-- One use of an instruction moves at most one particle, along the jump. -/
lemma count_useInstr (a x : Site d) (ins : Instr d) (η : Site d → Option ℕ)
    (h : 0 < actives (η a)) :
    count (useInstr d a ins η x) + (if x = a ∧ ins ≠ none then 1 else 0)
      = count (η x) + (if ∃ p, ins = some p ∧ nbr a p = x then 1 else 0) := by
  cases ins with
  | none =>
    by_cases hx : x = a
    · subst hx; simp [useInstr, count_sleepTry]
    · simp [useInstr, Function.update_of_ne hx]
  | some p =>
    have e : count (η a) = actives (η a) := by
      cases hη : η a with
      | none => simp [hη, actives] at h
      | some k => rfl
    simp only [useInstr, ne_eq, reduceCtorEq, not_false_eq_true, and_true, Option.some.injEq,
      exists_eq_left']
    by_cases hx : x = a
    · subst hx
      rw [Function.update_of_ne (nbr_ne_self x p).symm, Function.update_self,
        ite_eq_left rfl, ite_eq_right (nbr_ne_self x p)]
      change actives (η x) - 1 + 1 = count (η x) + 0
      omega
    · by_cases hp : nbr a p = x
      · subst hp
        rw [Function.update_self, count_arrive', Function.update_of_ne hx, ite_eq_right hx,
          ite_eq_left rfl]
      · rw [Function.update_of_ne (Ne.symm hp), Function.update_of_ne hx, ite_eq_right hx,
          ite_eq_right hp]

lemma jumpsOut_succ (ω : Stacks d) (x : Site d) (k : ℕ) :
    jumpsOut d ω x (k + 1) = jumpsOut d ω x k + if ω.2 x k ≠ none then 1 else 0 := by
  unfold jumpsOut
  rw [Finset.range_add_one, Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rw [add_zero]

lemma jumpsTo_add_one (ω : Stacks d) (y x : Site d) (k : ℕ) :
    jumpsTo d ω y x (k + 1) =
      jumpsTo d ω y x k + if ∃ p, ω.2 y k = some p ∧ nbr y p = x then 1 else 0 := by
  unfold jumpsTo
  rw [Finset.range_add_one, Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rw [add_zero]

/-- Particles at `x`: the initial ones, plus the arrivals, minus the departures. -/
lemma count_runList (hth : ∀ x, 1 ≤ th x) (hl : LegalFor th ω l) (x : Site d) :
    count ((runList ω l).1 x) + jumpsOut d (stk ω) x (l.count x)
      = count (initState ω.1 x)
        + ∑ y ∈ Finset.univ.image (nbr x), jumpsTo d (stk ω) y x (l.count y) := by
  induction l using List.reverseRecOn with
  | nil => simp [jumpsOut, jumpsTo]
  | append_singleton l a ih =>
    rw [legalFor_snoc] at hl
    have ha : 0 < actives ((runList ω l).1 a) := by exact_mod_cast (hth a).trans hl.2
    have ih := ih hl.1
    have hc := count_useInstr a x (ω.2 a (l.count a)) (runList ω l).1 ha
    have hout : jumpsOut d (stk ω) x ((l ++ [a]).count x)
        = jumpsOut d (stk ω) x (l.count x)
          + if x = a ∧ ω.2 a (l.count a) ≠ none then 1 else 0 := by
      rw [List.count_append, List.count_singleton]
      by_cases hx : x = a
      · subst hx; simp [jumpsOut_succ, stk]
      · simp [hx, Ne.symm hx]
    have hin : ∑ y ∈ Finset.univ.image (nbr x), jumpsTo d (stk ω) y x ((l ++ [a]).count y)
        = (∑ y ∈ Finset.univ.image (nbr x), jumpsTo d (stk ω) y x (l.count y))
          + if ∃ p, ω.2 a (l.count a) = some p ∧ nbr a p = x then 1 else 0 := by
      have h1 : ∀ y, jumpsTo d (stk ω) y x ((l ++ [a]).count y)
          = jumpsTo d (stk ω) y x (l.count y) + if y = a then
              (if ∃ p, ω.2 a (l.count a) = some p ∧ nbr a p = x then 1 else 0) else 0 := by
        intro y
        rw [List.count_append, List.count_singleton]
        by_cases hy : y = a
        · subst hy; simp [jumpsTo_add_one, stk]
        · simp [hy, Ne.symm hy]
      rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_add_distrib, Finset.sum_ite_eq']
      congr 1
      by_cases hP : ∃ p, ω.2 a (l.count a) = some p ∧ nbr a p = x
      · obtain ⟨p, -, hp⟩ := hP
        rw [ite_eq_left (Finset.mem_image.2
          ⟨(p.1, !p.2), Finset.mem_univ _, hp ▸ nbr_nbr_not a p⟩)]
      · simp [hP]
    rw [runList_snoc_fst, hout, hin]
    omega

theorem RunFactsPiece_holds : RunFactsPiece := fun _ ω =>
  ⟨runList_snd ω, fun th l a => legalFor_snoc th ω l a, fun _ _ _ h hl => hl.anti h,
    fun _ _ hth hl x => count_runList hth hl x⟩

end ArwThreshold
