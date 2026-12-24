/-
`RunPiece` (line 93 of the text): the counters of a run, one more toppling, legality of one more
toppling, and the particle balance, an equality for legal lists and an inequality for arbitrary
ones. Any set of sites and any stacks of moves.
-/
import LongRange.ModelPieces

open ArwMonotonicity ArwDensity

namespace ArwLongrange

variable {V : Type} [DecidableEq V]

private lemma mrun_snoc (s : MStacks V) (η : Conf V) (l : List V) (a : V) :
    mrun s η (l ++ [a])
      = (move a (s a ((mrun s η l).2 a)) (mrun s η l).1,
          Function.update (mrun s η l).2 a ((mrun s η l).2 a + 1)) := by
  simp [mrun, List.foldl_append]

private lemma mrun_counter (s : MStacks V) (η : Conf V) (l : List V) (z : V) :
    (mrun s η l).2 z = l.count z := by
  induction l using List.reverseRecOn with
  | nil => simp [mrun]
  | append_singleton l a ih =>
    rw [mrun_snoc, List.count_append, List.count_singleton]
    by_cases h : z = a
    · subst h
      simp [ih]
    · simp [h, ih, Ne.symm h]

private lemma mrun_snoc_fst (s : MStacks V) (η : Conf V) (l : List V) (a : V) :
    (mrun s η (l ++ [a])).1 = move a (s a (l.count a)) (mrun s η l).1 := by
  rw [mrun_snoc, mrun_counter]

private lemma legal_snoc (θ : V → ℕ∞) (s : MStacks V) (η : Conf V) (l : List V) (a : V) :
    TLegal θ s η (l ++ [a]) ↔
      TLegal θ s η l ∧ θ a ≤ (actives ((mrun s η l).1 a) : ℕ∞) := by
  have old : ∀ (k : ℕ) (hk : k < l.length) (h : k < (l ++ [a]).length),
      (θ (l ++ [a])[k] ≤ (actives ((mrun s η ((l ++ [a]).take k)).1 (l ++ [a])[k]) : ℕ∞)
        ↔ θ l[k] ≤ (actives ((mrun s η (l.take k)).1 l[k]) : ℕ∞)) := by
    intro k hk h
    rw [List.getElem_append_left hk, List.take_append_of_le_length hk.le]
  have new : ∀ h : l.length < (l ++ [a]).length,
      (θ (l ++ [a])[l.length]
          ≤ (actives ((mrun s η ((l ++ [a]).take l.length)).1 (l ++ [a])[l.length]) : ℕ∞)
        ↔ θ a ≤ (actives ((mrun s η l).1 a) : ℕ∞)) := by
    intro h
    rw [List.getElem_concat_length rfl, List.take_left]
  have len : (l ++ [a]).length = l.length + 1 := by simp
  constructor
  · intro H
    exact ⟨fun k hk => (old k hk (by omega)).mp (H k (by omega)),
      (new (by omega)).mp (H l.length (by omega))⟩
  · rintro ⟨H, Ha⟩ k hk
    rcases Nat.lt_or_ge k l.length with h | h
    · exact (old k h hk).mpr (H k h)
    · obtain rfl : k = l.length := by omega
      exact (new hk).mpr Ha

private lemma departures_snoc (s : MStacks V) (l : List V) (a x : V) :
    departures s x ((l ++ [a]).count x)
      = departures s x (l.count x) + if x = a ∧ s a (l.count a) ≠ none then 1 else 0 := by
  rw [List.count_append, List.count_singleton]
  by_cases h : x = a
  · subst h
    simp only [BEq.rfl, ite_true, departures, Finset.range_add_one, Finset.filter_insert, true_and]
    split
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp
  · simp [h, Ne.symm h]

private lemma arrivals_snoc (s : MStacks V) (l : List V) (a x : V) :
    arrivals s (l ++ [a]) x
      = arrivals s l x + if s a (l.count a) = some (some x) then 1 else 0 := by
  have hsub : arrivals s l x = ∑ y ∈ (l ++ [a]).toFinset,
      ((Finset.range (l.count y)).filter fun j => s y j = some (some x)).card := by
    refine Finset.sum_subset (fun y hy => ?_) (fun y _ hy => ?_)
    · rw [List.mem_toFinset] at hy ⊢
      exact List.mem_append_left _ hy
    · rw [List.mem_toFinset] at hy
      simp [List.count_eq_zero_of_not_mem hy]
  have hterm : ∀ y, ((Finset.range ((l ++ [a]).count y)).filter
        fun j => s y j = some (some x)).card
      = ((Finset.range (l.count y)).filter fun j => s y j = some (some x)).card
        + if a = y then (if s a (l.count a) = some (some x) then 1 else 0) else 0 := by
    intro y
    rw [List.count_append, List.count_singleton]
    by_cases h : a = y
    · subst h
      simp only [BEq.rfl, ite_true, Finset.range_add_one, Finset.filter_insert]
      split
      · rw [Finset.card_insert_of_notMem (by simp)]
      · simp
    · simp [h]
  rw [hsub, arrivals, Finset.sum_congr rfl fun y _ => hterm y, Finset.sum_add_distrib,
    Finset.sum_ite_eq, ite_eq_left (by simp)]

/-- A departure removes at most one particle, and exactly one when there is an active one. -/
private lemma count_leave (η : Conf V) (a x : V) :
    ArwMonotonicity.count (η x)
        ≤ ArwMonotonicity.count (leave η a x) + (if x = a then 1 else 0) ∧
      (0 < actives (η a) →
        ArwMonotonicity.count (leave η a x) + (if x = a then 1 else 0)
          = ArwMonotonicity.count (η x)) := by
  by_cases h : x = a
  · subst h
    rcases hx : η x with _ | k <;>
      simp [leave, hx, actives, ArwMonotonicity.count]
    all_goals omega
  · simp [leave, h]

private lemma count_arrive_add (o : Option ℕ) :
    ArwMonotonicity.count (arrive o) = ArwMonotonicity.count o + 1 := by
  cases o <;> rfl

/-- The balance of one move. -/
private lemma count_move (η : Conf V) (a x : V) (m : Move V) :
    ArwMonotonicity.count (η x) + (if m = some (some x) then 1 else 0)
        ≤ ArwMonotonicity.count (move a m η x) + (if x = a ∧ m ≠ none then 1 else 0) ∧
      (0 < actives (η a) →
        ArwMonotonicity.count (move a m η x) + (if x = a ∧ m ≠ none then 1 else 0)
          = ArwMonotonicity.count (η x) + (if m = some (some x) then 1 else 0)) := by
  rcases m with _ | _ | j
  · have h : ArwMonotonicity.count (attempt η a x) = ArwMonotonicity.count (η x) := by
      by_cases hx : x = a
      · subst hx
        simp [attempt, count_sleepTry]
      · simp [attempt, hx]
    simp [move, h]
  · have h := count_leave η a x
    simpa [move] using h
  · have h := count_leave η a x
    have hj : ArwMonotonicity.count (jump η a j x)
        = ArwMonotonicity.count (leave η a x) + if j = x then 1 else 0 := by
      by_cases hx : x = j
      · subst hx
        simp [jump, count_arrive_add]
      · simp [jump, hx, Ne.symm hx]
    have e1 : (if (some (some j) : Move V) = some (some x) then 1 else 0)
        = if j = x then 1 else 0 := by simp
    have e2 : (if x = a ∧ (some (some j) : Move V) ≠ none then 1 else 0)
        = if x = a then 1 else 0 := by simp
    simp only [move, hj, e1, e2]
    exact ⟨by have := h.1; omega, fun ha => by have := h.2 ha; omega⟩

theorem RunPiece_holds : RunPiece := by
  intro V _ s η
  refine ⟨mrun_counter s η, mrun_snoc_fst s η, fun θ l a => legal_snoc θ s η l a, ?_, ?_⟩
  · intro θ l hθ hl x
    induction l using List.reverseRecOn with
    | nil => simp [mrun, departures, arrivals]
    | append_singleton l a ih =>
      rw [legal_snoc] at hl
      have ha : 0 < actives ((mrun s η l).1 a) := by
        have := (hθ a).trans hl.2
        exact_mod_cast this
      have h := (count_move (mrun s η l).1 a x (s a (l.count a))).2 ha
      have := ih hl.1
      rw [mrun_snoc_fst, departures_snoc, arrivals_snoc]
      omega
  · intro l x
    induction l using List.reverseRecOn with
    | nil => simp [mrun, departures, arrivals]
    | append_singleton l a ih =>
      have h := (count_move (mrun s η l).1 a x (s a (l.count a))).1
      rw [mrun_snoc_fst, departures_snoc, arrivals_snoc]
      omega

end ArwLongrange
