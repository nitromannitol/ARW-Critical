/-
`ComparisonPiece` (line 93 of the text): the comparison at a first excess. A list which uses every
site at least as often as a legal one, with at least the same deliveries and from a larger
configuration, has at least as many active particles where the two use a site equally often.

By the balance of `RunPiece` there are at least as many particles. Only a sleeper in the larger
system needs a second look: then the last move of the site is a sleep in both systems, or the site
was not toppled and received nothing, and in the legal system it holds no lone active particle.
-/
import LongRange.ModelPieces

open ArwMonotonicity ArwDensity

namespace ArwLongrange

variable {V : Type} [DecidableEq V]

/-- A move changes another site only by delivering a particle to it. -/
private lemma move_other {a x : V} (h : x ≠ a) (m : Move V) (η : Conf V) :
    move a m η x = η x ∨ move a m η x = arrive (η x) := by
  rcases m with _ | _ | j
  · exact Or.inl (by simp [move, attempt, h])
  · exact Or.inl (by simp [move, leave, h])
  · by_cases hj : x = j
    · subst hj
      exact Or.inr (by simp [move, jump, leave, h])
    · exact Or.inl (by simp [move, jump, leave, h, hj])

private lemma arrive_two (o : Option ℕ) (h : o = none ∨ 2 ≤ ArwMonotonicity.count o) :
    arrive o = none ∨ 2 ≤ ArwMonotonicity.count (arrive o) := by
  rcases o with _ | k
  · exact Or.inr le_rfl
  · refine Or.inr ?_
    have : 2 ≤ k := h.resolve_left (by simp)
    exact this.trans (Nat.le_succ k)

/-- After a legal list, a sleeper which was not toppled, or a site whose last move was a sleep,
does not hold a lone active particle. -/
private lemma no_lone (hR : RunPiece) (θ : V → ℕ∞) (s : MStacks V) (η : Conf V)
    (hθ : ∀ x, 1 ≤ θ x) (l : List V) (hl : TLegal θ s η l) (x : V)
    (h : l.count x = 0 ∧ η x = none ∨ 0 < l.count x ∧ s x (l.count x - 1) = none) :
    (mrun s η l).1 x = none ∨ 2 ≤ ArwMonotonicity.count ((mrun s η l).1 x) := by
  obtain ⟨-, snoc, legal, -, -⟩ := hR V s η
  induction l using List.reverseRecOn with
  | nil =>
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inl (by simpa [mrun] using h)
    · simp at h
  | append_singleton l a ih =>
    obtain ⟨hl, ha⟩ := (legal θ l a).mp hl
    rw [snoc]
    by_cases hx : x = a
    · subst hx
      rw [List.count_append, List.count_singleton_self] at h
      have hm : s x (l.count x) = none := by
        rcases h with ⟨h, -⟩ | ⟨-, h⟩
        · omega
        · simpa using h
      have hpos : 0 < actives ((mrun s η l).1 x) := by
        have := (hθ x).trans ha
        exact_mod_cast this
      rw [hm]
      simp only [move, attempt, Function.update_self]
      generalize (mrun s η l).1 x = o at hpos ⊢
      rcases o with _ | _ | _ | k
      · simp [actives] at hpos
      · simp [actives] at hpos
      · exact Or.inl rfl
      · exact Or.inr (Nat.le_add_left 2 k)
    · have hc : (l ++ [a]).count x = l.count x := by
        simp [List.count_append, Ne.symm hx]
      rw [hc] at h
      have := ih hl h
      rcases move_other hx (s a (l.count a)) (mrun s η l).1 with e | e
      · rw [e]; exact this
      · rw [e]; exact arrive_two _ this

/-- After any list, a sleeper was not toppled and was there at the start, or the last move of the
site was a sleep. -/
private lemma sleeper_from (hR : RunPiece) (s : MStacks V) (η : Conf V) (l : List V) (x : V)
    (h : (mrun s η l).1 x = none) :
    l.count x = 0 ∧ η x = none ∨ 0 < l.count x ∧ s x (l.count x - 1) = none := by
  obtain ⟨-, snoc, -, -, -⟩ := hR V s η
  induction l using List.reverseRecOn with
  | nil => exact Or.inl ⟨rfl, by simpa [mrun] using h⟩
  | append_singleton l a ih =>
    rw [snoc] at h
    by_cases hx : x = a
    · subst hx
      refine Or.inr ?_
      rw [List.count_append, List.count_singleton_self]
      refine ⟨Nat.succ_pos _, ?_⟩
      rw [Nat.add_sub_cancel]
      rcases hm : s x (l.count x) with _ | _ | j
      · rfl
      · simp [hm, move, leave] at h
      · rw [hm] at h
        by_cases hj : x = j
        · subst hj
          rcases hz : leave (mrun s η l).1 x x with _ | k <;>
            simp [move, jump, hz, arrive] at h
        · simp [move, jump, leave, hj] at h
    · have hc : (l ++ [a]).count x = l.count x := by
        simp [List.count_append, Ne.symm hx]
      rw [hc]
      refine ih ?_
      rcases move_other hx (s a (l.count a)) (mrun s η l).1 with e | e
      · rwa [e] at h
      · rw [e] at h
        rcases hz : (mrun s η l).1 x with _ | k <;> simp [hz, arrive] at h

private lemma actives_le_count (o : Option ℕ) : actives o ≤ ArwMonotonicity.count o := by
  cases o
  · exact Nat.zero_le _
  · exact le_rfl

theorem ComparisonPiece_holds : ComparisonPiece := by
  intro hR V _ θ s s' η η' l l' hθ hs hη hl hc x hx
  have hne : ∀ y j, s y j ≠ none ↔ s' y j ≠ none := by
    intro y j
    rcases hs y j with h | ⟨h, h'⟩
    · rw [h]
    · simp [h, h']
  have hdel : ∀ y j, s y j = some (some x) → s' y j = some (some x) := by
    intro y j hy
    rcases hs y j with h | ⟨h, -⟩
    · rw [← h, hy]
    · rw [h] at hy
      simp at hy
  have hdep : departures s x (l.count x) = departures s' x (l'.count x) := by
    rw [hx]
    exact congrArg Finset.card (Finset.filter_congr fun j _ => hne x j)
  have harr : arrivals s l x ≤ arrivals s' l' x := by
    refine (Finset.sum_le_sum fun y _ => Finset.card_le_card fun j hj => ?_).trans
      (Finset.sum_le_sum_of_subset fun y hy => ?_)
    · rw [Finset.mem_filter, Finset.mem_range] at hj ⊢
      exact ⟨hj.1.trans_le (hc y), hdel y j hj.2⟩
    · rw [List.mem_toFinset, ← List.count_pos_iff] at hy ⊢
      exact hy.trans_le (hc y)
  have hconf : ArwMonotonicity.count (η x) ≤ ArwMonotonicity.count (η' x) := by
    have := hη x
    revert this
    rcases η x with _ | _ | a <;> rcases η' x with _ | _ | b <;>
      simp [confRank, ArwMonotonicity.count]
  have bal := (hR V s η).2.2.2.1 θ l hθ hl x
  have ineq := (hR V s' η').2.2.2.2 l' x
  have hcount : ArwMonotonicity.count ((mrun s η l).1 x)
      ≤ ArwMonotonicity.count ((mrun s' η' l').1 x) := by omega
  rcases ht : (mrun s' η' l').1 x with _ | k
  swap
  · rw [ht] at hcount
    exact (actives_le_count _).trans hcount
  have hcount1 : ArwMonotonicity.count ((mrun s η l).1 x) ≤ 1 := by
    rw [ht] at hcount
    exact hcount
  have key : (mrun s η l).1 x = none ∨ 2 ≤ ArwMonotonicity.count ((mrun s η l).1 x) →
      actives ((mrun s η l).1 x) ≤ actives (none : Option ℕ) := by
    rintro (h | h)
    · rw [h]
    · omega
  rcases sleeper_from hR s' η' l' x ht with ⟨h0, h0'⟩ | ⟨hpos, hsleep⟩
  · have hrank : confRank (η x) ≤ 1 := by
      have := hη x
      rwa [h0'] at this
    rcases hηx : η x with _ | _ | a
    · exact key (no_lone hR θ s η hθ l hl x (Or.inl ⟨hx ▸ h0, hηx⟩))
    · have hd' : departures s' x (l'.count x) = 0 := by simp [departures, h0]
      have h1 : ArwMonotonicity.count (η' x) = 1 := by rw [h0']; rfl
      have h2 : ArwMonotonicity.count ((mrun s' η' l').1 x) = 1 := by rw [ht]; rfl
      have h3 : ArwMonotonicity.count (η x) = 0 := by rw [hηx]; rfl
      have := actives_le_count ((mrun s η l).1 x)
      omega
    · rw [hηx] at hrank
      simp [confRank] at hrank
  · refine key (no_lone hR θ s η hθ l hl x (Or.inr ⟨hx ▸ hpos, ?_⟩))
    rw [← hx]
    rcases hs x (l'.count x - 1) with h | ⟨-, h⟩
    · rw [h, hsleep]
    · exact absurd hsleep h

end ArwLongrange
