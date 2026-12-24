/-
Least action for topplings with thresholds: a stabilizing legal list uses every site at least as
often as any legal list, and two stabilizing legal lists end in the same state.
-/
import Threshold.Pieces
import ArwDensity.Conservation

open ArwMonotonicity ArwDensity

namespace ArwThreshold

variable {d : ℕ}

/-! ### One toppling at the end of a list -/

private lemma topple_snoc (ω : Env d) (l : List (Site d)) (a : Site d) :
    (runList ω (l ++ [a])).1 = useInstr d a (ω.2 a ((runList ω l).2 a)) (runList ω l).1 ∧
      (runList ω (l ++ [a])).2 =
        Function.update (runList ω l).2 a ((runList ω l).2 a + 1) := by
  simp [runList, List.foldl_append, toppleAt, stk]

private lemma counter_eq (ω : Env d) (l : List (Site d)) (x : Site d) :
    (runList ω l).2 x = l.count x := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [(topple_snoc ω l a).2, List.count_append, List.count_singleton]
    by_cases h : x = a
    · subst h; simp [ih]
    · simp [Function.update_of_ne h, ih, Ne.symm h]

private lemma state_snoc (ω : Env d) (l : List (Site d)) (a : Site d) :
    (runList ω (l ++ [a])).1 = useInstr d a (ω.2 a (l.count a)) (runList ω l).1 := by
  rw [(topple_snoc ω l a).1, counter_eq]

private lemma legalFor_snoc {th : Site d → ℕ∞} {ω : Env d} {l : List (Site d)} {a : Site d}
    (h : LegalFor th ω (l ++ [a])) :
    LegalFor th ω l ∧ th a ≤ (actives ((runList ω l).1 a) : ℕ∞) := by
  refine ⟨fun k hk => ?_, ?_⟩
  · have := h k (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hk, List.take_append_of_le_length hk.le] at this
  · have := h l.length (by simp)
    simpa using this

/-- A toppled site has an active particle. -/
private lemma active_of_legal {th : Site d → ℕ∞} (hth : ∀ x, 1 ≤ th x) {ω : Env d}
    {l : List (Site d)} {a : Site d} (h : LegalFor th ω (l ++ [a])) :
    ∃ j, 1 ≤ j ∧ (runList ω l).1 a = some j := by
  have h1 : (1 : ℕ∞) ≤ (actives ((runList ω l).1 a) : ℕ∞) :=
    le_trans (hth a) (legalFor_snoc h).2
  cases e : (runList ω l).1 a with
  | none => rw [e] at h1; simp [actives] at h1
  | some j => rw [e] at h1; exact ⟨j, by simpa [actives] using h1, rfl⟩

/-! ### Particles are conserved -/

private lemma jumpsOut_succ' (ω : Stacks d) (x : Site d) (k : ℕ) :
    jumpsOut d ω x (k + 1) = jumpsOut d ω x k + if ω.2 x k ≠ none then 1 else 0 := by
  unfold jumpsOut
  rw [Finset.range_add_one, Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rw [add_zero]

/-- The arrivals at `x` after one more toppling, at `a`. -/
private lemma arrivals_snoc (ω : Env d) (l : List (Site d)) (a x : Site d) :
    ∑ y ∈ Finset.univ.image (nbr x), jumpsTo d (stk ω) y x ((l ++ [a]).count y)
      = (∑ y ∈ Finset.univ.image (nbr x), jumpsTo d (stk ω) y x (l.count y))
        + if ∃ p, ω.2 a (l.count a) = some p ∧ nbr a p = x then 1 else 0 := by
  have h : ∀ y, jumpsTo d (stk ω) y x ((l ++ [a]).count y)
      = jumpsTo d (stk ω) y x (l.count y)
        + if y = a then (if ∃ p, ω.2 a (l.count a) = some p ∧ nbr a p = x then 1 else 0)
          else 0 := by
    intro y
    rw [List.count_append, List.count_singleton]
    by_cases hy : y = a
    · subst hy
      simp only [beq_self_eq_true, ite_true, jumpsTo_succ]
      rfl
    · simp [hy, Ne.symm hy]
  rw [Finset.sum_congr rfl fun y _ => h y, Finset.sum_add_distrib, Finset.sum_ite_eq']
  congr 1
  by_cases hj : ∃ p, ω.2 a (l.count a) = some p ∧ nbr a p = x
  · have ha : a ∈ Finset.univ.image (nbr x) := by
      obtain ⟨p, -, hp⟩ := hj
      refine Finset.mem_image.2 ⟨(p.1, !p.2), Finset.mem_univ _, ?_⟩
      subst hp
      funext i
      by_cases hi : i = p.1
      · subst hi
        cases h2 : p.2 <;> simp [nbr, h2]
      · simp [nbr, hi]
    rw [ite_eq_left ha]
  · simp [hj]

private lemma particles {th : Site d → ℕ∞} (hth : ∀ x, 1 ≤ th x) (ω : Env d)
    (l : List (Site d)) (hl : LegalFor th ω l) (x : Site d) :
    ArwMonotonicity.count ((runList ω l).1 x) + jumpsOut d (stk ω) x (l.count x)
      = ArwMonotonicity.count (initState ω.1 x)
        + ∑ y ∈ Finset.univ.image (nbr x), jumpsTo d (stk ω) y x (l.count y) := by
  induction l using List.reverseRecOn with
  | nil => simp [runList, jumpsOut, jumpsTo]
  | append_singleton l a ih =>
    obtain ⟨j, hj, ha⟩ := active_of_legal hth hl
    have ih := ih (legalFor_snoc hl).1
    rw [arrivals_snoc, state_snoc, List.count_append, List.count_singleton]
    by_cases hx : x = a
    · subst hx
      have hself : ¬ ∃ p, ω.2 x (l.count x) = some p ∧ nbr x p = x :=
        fun ⟨p, _, hp⟩ => nbr_ne x p hp
      rw [ite_eq_right hself]
      simp only [beq_self_eq_true, ite_true, jumpsOut_succ', add_zero]
      have hs : (stk ω).2 x (l.count x) = ω.2 x (l.count x) := rfl
      rw [hs]
      cases e : ω.2 x (l.count x) with
      | none => simp only [useInstr, Function.update_self, count_sleepTry, ne_eq,
          not_true_eq_false, ite_false, add_zero]; exact ih
      | some p =>
        have h2 : useInstr d x (some p) (runList ω l).1 x = some (j - 1) := by
          simp [useInstr, Function.update_of_ne (nbr_ne x p).symm, ha, actives]
        rw [ha] at ih
        rw [h2]
        simp only [ArwMonotonicity.count, ne_eq, reduceCtorEq, not_false_eq_true, ite_true] at ih ⊢
        omega
    · have h1 : ArwMonotonicity.count (useInstr d a (ω.2 a (l.count a)) (runList ω l).1 x)
          = ArwMonotonicity.count ((runList ω l).1 x)
            + if ∃ p, ω.2 a (l.count a) = some p ∧ nbr a p = x then 1 else 0 := by
        cases e : ω.2 a (l.count a) with
        | none => simp [useInstr, Function.update_of_ne hx]
        | some p =>
          by_cases hp : nbr a p = x
          · subst hp
            simp [useInstr, Function.update_of_ne hx, count_arrive']
          · simp [useInstr, Function.update_of_ne (Ne.symm hp), Function.update_of_ne hx, hp]
      have h0 : (if (a == x) = true then 1 else 0) = 0 := by simp [Ne.symm hx]
      rw [h1, h0, add_zero]
      omega

/-! ### When a site is asleep -/

/-- The last use at `x` was a sleep, or `x` was never used and held a sleeper at the start. -/
private def Dozing (ω : Env d) (x : Site d) (k : ℕ) : Prop :=
  if k = 0 then initState ω.1 x = none else ω.2 x (k - 1) = none

private lemma asleep {th : Site d → ℕ∞} (hth : ∀ x, 1 ≤ th x) (ω : Env d) (l : List (Site d))
    (hl : LegalFor th ω l) (x : Site d) :
    (Dozing ω x (l.count x) →
        (runList ω l).1 x = none ∨ 2 ≤ ArwMonotonicity.count ((runList ω l).1 x)) ∧
      ((runList ω l).1 x = none → Dozing ω x (l.count x)) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨fun h => Or.inl (by simpa [Dozing, runList] using h),
      fun h => by simpa [Dozing, runList] using h⟩
  | append_singleton l a ih =>
    obtain ⟨j, hj, ha⟩ := active_of_legal hth hl
    have ih := ih (legalFor_snoc hl).1
    rw [state_snoc, List.count_append, List.count_singleton]
    by_cases hx : x = a
    · subst hx
      have hd : Dozing ω x (l.count x + if (x == x) = true then 1 else 0)
          ↔ ω.2 x (l.count x) = none := by simp [Dozing]
      rw [hd]
      cases e : ω.2 x (l.count x) with
      | none =>
        have h2 : useInstr d x none (runList ω l).1 x = sleepTry (some j) := by
          simp [useInstr, ha]
        rw [h2]
        refine ⟨fun _ => ?_, fun _ => rfl⟩
        rcases eq_or_lt_of_le hj with rfl | h
        · exact Or.inl rfl
        · obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
          exact Or.inr (by simp [sleepTry, ArwMonotonicity.count])
      | some p =>
        have h2 : useInstr d x (some p) (runList ω l).1 x = some (j - 1) := by
          simp [useInstr, Function.update_of_ne (nbr_ne x p).symm, ha, actives]
        rw [h2]
        exact ⟨fun h => by simp at h, fun h => by simp at h⟩
    · have h0 : (if (a == x) = true then 1 else 0) = 0 := by simp [Ne.symm hx]
      rw [h0, add_zero]
      have h1 : useInstr d a (ω.2 a (l.count a)) (runList ω l).1 x = (runList ω l).1 x ∨
          useInstr d a (ω.2 a (l.count a)) (runList ω l).1 x = arrive ((runList ω l).1 x) := by
        cases e : ω.2 a (l.count a) with
        | none => exact Or.inl (by simp [useInstr, Function.update_of_ne hx])
        | some p =>
          by_cases hp : nbr a p = x
          · subst hp
            exact Or.inr (by simp [useInstr, Function.update_of_ne hx])
          · exact Or.inl (by
              simp [useInstr, Function.update_of_ne (Ne.symm hp), Function.update_of_ne hx])
      rcases h1 with h1 | h1
      · rw [h1]; exact ih
      · rw [h1]
        refine ⟨fun h => Or.inr ?_, fun h => ?_⟩
        · rw [count_arrive']
          rcases ih.1 h with h' | h'
          · rw [h']; simp [ArwMonotonicity.count]
          · omega
        · cases e : (runList ω l).1 x <;> simp [e, arrive] at h

/-! ### Least action -/

private lemma arrivals_mono (ω : Env d) {l m : List (Site d)} (h : ∀ y, l.count y ≤ m.count y)
    (x : Site d) :
    ∑ y ∈ Finset.univ.image (nbr x), jumpsTo d (stk ω) y x (l.count y)
      ≤ ∑ y ∈ Finset.univ.image (nbr x), jumpsTo d (stk ω) y x (m.count y) :=
  Finset.sum_le_sum fun y _ => jumpsTo_mono _ _ _ (h y)

private lemma count_le {th : Site d → ℕ∞} (hth : ∀ x, 1 ≤ th x) (ω : Env d)
    {m : List (Site d)} (hm : LegalFor th ω m) (hs : StableFor th ω m) (l : List (Site d))
    (hl : LegalFor th ω l) (x : Site d) : l.count x ≤ m.count x := by
  induction l using List.reverseRecOn generalizing x with
  | nil => simp
  | append_singleton l a ih =>
    have hl' := (legalFor_snoc hl).1
    have ih := ih hl'
    rw [List.count_append, List.count_singleton]
    by_cases hx : x = a
    swap
    · simpa [Ne.symm hx] using ih x
    subst hx
    simp only [beq_self_eq_true, ite_true]
    refine Nat.succ_le_of_lt (lt_of_le_of_ne (ih x) fun hk => ?_)
    obtain ⟨j, hj, ha⟩ := active_of_legal hth hl
    have hth' : th x ≤ (j : ℕ∞) := by
      have := (legalFor_snoc hl).2
      rwa [ha] at this
    have hc : j ≤ ArwMonotonicity.count ((runList ω m).1 x) := by
      have h1 := particles hth ω l hl' x
      have h2 := particles hth ω m hm x
      have h3 := arrivals_mono ω ih x
      have h4 : ArwMonotonicity.count (some j) = j := rfl
      rw [ha, hk, h4] at h1
      omega
    have hst := hs x
    cases e : (runList ω m).1 x with
    | some i =>
      rw [e] at hc hst
      simp only [ArwMonotonicity.count] at hc
      have : (i : ℕ∞) < (i : ℕ∞) :=
        lt_of_lt_of_le hst (le_trans hth' (by exact_mod_cast hc))
      exact lt_irrefl _ this
    | none =>
      rw [e] at hc
      simp only [ArwMonotonicity.count] at hc
      have hdz := (asleep hth ω m hm x).2 e
      rw [← hk] at hdz
      rcases (asleep hth ω l hl' x).1 hdz with h | h
      · rw [ha] at h; simp at h
      · rw [ha] at h
        simp only [ArwMonotonicity.count] at h
        omega

theorem LeastActionPiece_holds : LeastActionPiece := by
  intro d th ω hth l m hl hm hs
  refine ⟨count_le hth ω hm hs l hl, fun hsl => ?_⟩
  have hk : ∀ x, l.count x = m.count x := fun x =>
    le_antisymm (count_le hth ω hm hs l hl x) (count_le hth ω hl hsl m hm x)
  refine Prod.ext (funext fun x => ?_) (funext fun x => by rw [counter_eq, counter_eq, hk])
  have h1 := particles hth ω l hl x
  have h2 := particles hth ω m hm x
  have h3 : ∑ y ∈ Finset.univ.image (nbr x), jumpsTo d (stk ω) y x (l.count y)
      = ∑ y ∈ Finset.univ.image (nbr x), jumpsTo d (stk ω) y x (m.count y) :=
    Finset.sum_congr rfl fun y _ => by rw [hk]
  rw [hk x, h3] at h1
  have hc : ArwMonotonicity.count ((runList ω l).1 x)
      = ArwMonotonicity.count ((runList ω m).1 x) := by omega
  have al := asleep hth ω l hl x
  have am := asleep hth ω m hm x
  rw [hk x] at al
  cases el : (runList ω l).1 x with
  | none =>
    rcases am.1 (al.2 el) with h | h
    · exact h.symm
    · rw [el] at hc
      simp only [ArwMonotonicity.count] at hc h
      omega
  | some i =>
    cases em : (runList ω m).1 x with
    | none =>
      rcases al.1 (am.2 em) with h | h
      · rw [el] at h; simp at h
      · rw [el, em] at hc
        rw [el] at h
        simp only [ArwMonotonicity.count] at hc h
        omega
    | some i' =>
      rw [el, em] at hc
      simp only [ArwMonotonicity.count] at hc
      rw [hc]

end ArwThreshold
