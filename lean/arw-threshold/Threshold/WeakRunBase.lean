/-
Lists of topplings: one more toppling, legality, the chosen list and its state.
-/
import Threshold.WeakRun

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwThreshold

namespace Weak

variable {d : ℕ}

lemma runList_append_one (ω : Env d) (l : List (Site d)) (a : Site d) :
    runList ω (l ++ [a]) = toppleAt d (stk ω) (runList ω l) a := by
  simp [runList, List.foldl_append]

lemma runList_uses (ω : Env d) (l : List (Site d)) (z : Site d) :
    (runList ω l).2 z = l.count z := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [runList_append_one]
    show Function.update (runList ω l).2 a ((runList ω l).2 a + 1) z = _
    rcases eq_or_ne z a with rfl | h
    · simp [ih]
    · simp [h, ih, Ne.symm h]

/-- The state after one more toppling. -/
lemma state_append_one (ω : Env d) (l : List (Site d)) (a : Site d) :
    (runList ω (l ++ [a])).1 = useInstr d a (ω.2 a (l.count a)) (runList ω l).1 := by
  rw [runList_append_one, ← runList_uses ω l a]
  rfl

lemma legalFor_append_one (th : Site d → ℕ∞) (ω : Env d) (l : List (Site d))
    (a : Site d) :
    LegalFor th ω (l ++ [a]) ↔
      LegalFor th ω l ∧ th a ≤ (actives ((runList ω l).1 a) : ℕ∞) := by
  constructor
  · intro h
    constructor
    · intro k hk
      have := h k (by simp; omega)
      rwa [List.getElem_append_left hk, List.take_append_of_le_length hk.le] at this
    · simpa using h l.length (by simp)
  · rintro ⟨h, ha⟩ k hk
    rcases lt_or_eq_of_le (show k ≤ l.length by simp at hk; omega) with hk' | rfl
    · rw [List.getElem_append_left hk', List.take_append_of_le_length hk'.le]
      exact h k hk'
    · simpa using ha

lemma legalFor_mono {th th' : Site d → ℕ∞} {ω : Env d} {l : List (Site d)}
    (h : ∀ x, th' x ≤ th x) (hl : LegalFor th ω l) : LegalFor th' ω l :=
  fun k hk => (h _).trans (hl k hk)

lemma one_le_thr (K H : Finset (Site d)) (x : Site d) : 1 ≤ thr K H x := by
  unfold thr
  split_ifs <;> simp

lemma thr_empty_le (K H : Finset (Site d)) (x : Site d) : thr K ∅ x ≤ thr K H x := by
  unfold thr
  split_ifs <;> simp_all

lemma mem_of_legal_thr {K H : Finset (Site d)} {a : Site d} {n : ℕ}
    (h : thr K H a ≤ (n : ℕ∞)) : a ∈ K := by
  by_contra ha
  simp [thr, ha] at h

lemma stab_spec {th : Site d → ℕ∞} {ω : Env d}
    (h : ∃ l, LegalFor th ω l ∧ StableFor th ω l) :
    LegalFor th ω (stabList th ω) ∧ StableFor th ω (stabList th ω) := by
  unfold stabList
  rw [dite_eq_left h]
  exact h.choose_spec

lemma final_eq (hLA : LeastActionPiece) {th : Site d → ℕ∞} {ω : Env d}
    (h1 : ∀ x, 1 ≤ th x) {l : List (Site d)} (hl : LegalFor th ω l) (hs : StableFor th ω l) :
    final th ω = (runList ω l).1 ∧ ∀ x, (stabList th ω).count x = l.count x := by
  obtain ⟨hm, hms⟩ := stab_spec ⟨l, hl, hs⟩
  have a := hLA d th ω h1 l _ hl hm hms
  have b := hLA d th ω h1 _ l hm hl hs
  exact ⟨congrArg Prod.fst (a.2 hs).symm, fun x => le_antisymm (b.1 x) (a.1 x)⟩

lemma nbr_ne (a : Site d) (p : Fin d × Bool) : nbr a p ≠ a := by
  intro h
  have := congrFun h p.1
  rcases p with ⟨i, b⟩
  cases b <;> simp [nbr] at this

end Weak

end ArwThreshold
