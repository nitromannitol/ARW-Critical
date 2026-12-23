import ArwDensity.MissPieces

/-
Lists of uses at sites of `ℤ^d`, and the count of particles: the number of particles at `y` plus
the number of uses at `y` is at least the initial number plus the number of jumps from `x` to `y`
among the uses at `x`.
-/

open ArwMonotonicity

namespace ArwDensity

variable {d : ℕ}

/-! ### Lists of uses, one use at the end -/

lemma runList_snoc (ω : Stacks d) (l : List (Site d)) (a : Site d) :
    runList d ω (l ++ [a]) = toppleAt d ω (runList d ω l) a := by
  simp [runList, List.foldl_append]

lemma runList_snd (ω : Stacks d) (l : List (Site d)) (z : Site d) :
    (runList d ω l).2 z = l.count z := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [runList_snoc, List.count_append, List.count_singleton]
    by_cases h : z = a
    · subst h; simp [toppleAt, ih]
    · simp [toppleAt, Function.update_of_ne h, ih, Ne.symm h]

lemma legal_nil (V : Finset (Site d)) (ω : Stacks d) : Legal d V ω [] := fun k h => by
  simp at h

lemma legal_snoc (V : Finset (Site d)) (ω : Stacks d) (l : List (Site d)) (a : Site d) :
    Legal d V ω (l ++ [a]) ↔
      Legal d V ω l ∧ a ∈ V ∧ 0 < actives ((runList d ω l).1 a) := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · have := h k (by rw [List.length_append]; omega)
      rwa [List.getElem_append_left hk, List.take_append_of_le_length hk.le] at this
    · have := h l.length (by simp)
      simpa using this
  · rintro ⟨h, ha⟩ k hk
    rw [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
    · rw [List.getElem_append_left hk', List.take_append_of_le_length hk'.le]
      exact h k hk'
    · simpa using ha

lemma Legal.mono {V W : Finset (Site d)} (h : V ⊆ W) {ω : Stacks d} {l : List (Site d)}
    (hl : Legal d V ω l) : Legal d W ω l :=
  fun k hk => ⟨h (hl k hk).1, (hl k hk).2⟩

/-! ### The count of particles -/

lemma nbr_ne (x : Site d) (p : Fin d × Bool) : nbr x p ≠ x := by
  intro h
  have := congrFun h p.1
  simp only [nbr, Function.update_self] at this
  split at this <;> omega

lemma jumpsTo_succ (ω : Stacks d) (x y : Site d) (k : ℕ) :
    jumpsTo d ω x y (k + 1) =
      jumpsTo d ω x y k + if ∃ p, ω.2 x k = some p ∧ nbr x p = y then 1 else 0 := by
  unfold jumpsTo
  rw [Finset.range_add_one, Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rw [add_zero]

lemma jumpsTo_mono (ω : Stacks d) (x y : Site d) : Monotone (jumpsTo d ω x y) :=
  fun _ _ h => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

/-- A use at another site does not remove a particle, and a jump to `y` adds one. -/
lemma count_useInstr_of_ne {y a : Site d} (h : y ≠ a) (ins : Instr d) (η : Site d → Option ℕ) :
    count (η y) + (if ∃ p, ins = some p ∧ nbr a p = y then 1 else 0) ≤
      count (useInstr d a ins η y) := by
  cases ins with
  | none => simp [useInstr, Function.update_of_ne h]
  | some p =>
    by_cases hp : nbr a p = y
    · subst hp
      simp [useInstr, Function.update_of_ne h, count_arrive']
    · simp [useInstr, Function.update_of_ne (Ne.symm hp), Function.update_of_ne h, hp]

/-- A use at `y` removes at most one particle from `y`. -/
lemma count_useInstr_self {y : Site d} (ins : Instr d) (η : Site d → Option ℕ)
    (h : 0 < actives (η y)) : count (η y) ≤ count (useInstr d y ins η y) + 1 := by
  cases ins with
  | none => simp [useInstr, count_sleepTry]
  | some p =>
    have e : useInstr d y (some p) η y = some (actives (η y) - 1) := by
      simp [useInstr, Function.update_of_ne (nbr_ne y p).symm]
    rw [e]
    cases hη : η y with
    | none => rw [hη] at h; simp [actives] at h
    | some k =>
      simp only [count, actives, Option.getD_some]
      omega

theorem conservation_holds : Conservation := by
  intro d V ω l hl x y hxy
  induction l using List.reverseRecOn with
  | nil => simp [runList, jumpsTo, count]
  | append_singleton l a ih =>
    rw [legal_snoc] at hl
    obtain ⟨hl, -, ha⟩ := hl
    have ih := ih hl
    have hs : (runList d ω (l ++ [a])).1 =
        useInstr d a (ω.2 a (l.count a)) (runList d ω l).1 := by
      rw [runList_snoc, toppleAt, runList_snd]
    rw [hs, List.count_append, List.count_append, List.count_singleton, List.count_singleton]
    by_cases hax : a = x
    · subst hax
      have h1 := count_useInstr_of_ne hxy.symm (ω.2 a (l.count a)) (runList d ω l).1
      simp only [beq_self_eq_true, ite_true, beq_iff_eq, ite_eq_right hxy, add_zero, jumpsTo_succ]
      omega
    · by_cases hay : a = y
      · subst hay
        have h1 := count_useInstr_self (ω.2 a (l.count a)) (runList d ω l).1 ha
        simp only [beq_iff_eq, ite_eq_right hax, add_zero, beq_self_eq_true, ite_true]
        omega
      · have h1 := count_useInstr_of_ne (Ne.symm hay) (ω.2 a (l.count a)) (runList d ω l).1
        simp only [beq_iff_eq, ite_eq_right hax, ite_eq_right hay, add_zero]
        omega

end ArwDensity
