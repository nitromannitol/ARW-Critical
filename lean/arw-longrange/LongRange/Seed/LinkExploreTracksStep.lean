/-
`LinkExplorePiece`: one step of the exploration keeps the relation between its words and the numbers
of the tree.
-/
import LongRange.Seed.LinkExploreTracks

open MeasureTheory ArwMonotonicity ArwLongrange.TreeMark ArwLongrange.TreeVisits
open scoped ENNReal

namespace ArwLongrange
namespace StageB
namespace Link

variable {d h : ℕ}

variable {d h : ℕ}

/-! ## One step keeps the relation -/

lemma waiting_cons {t : ℕ → TCell (Site d)} {m : ℕ} (hm : Present t m) :
    (List.range' m m).filter (fun j => decide (Present t j))
      = m :: (List.range' (m + 1) (m - 1)).filter fun j => decide (Present t j) := by
  have hm1 : 1 ≤ m := hm.1
  conv_lhs => arg 2; arg 2; rw [show m = (m - 1) + 1 by omega]
  rw [List.range'_succ, List.filter_cons, ite_eq_left (by simpa using hm)]

lemma range_waiting {m : ℕ} (hm : 1 ≤ m) :
    List.range' (m + 1) (m + 1) = List.range' (m + 1) (m - 1) ++ [2 * m, 2 * m + 1] := by
  have e : [2 * m, 2 * m + 1] = List.range' (m + 1 + (m - 1)) 2 := by
    rw [show m + 1 + (m - 1) = 2 * m by omega]
    rfl
  rw [e, List.range'_append_1, show m - 1 + 2 = m + 1 by omega]

section Step

variable {t : ℕ → TCell (Site d)} {e : ℕ → List (Fin 2)} {m : ℕ} {k : List ℕ}
  {z : Site d} {b nf : Bool} {kk : Fin 3}

lemma present_new (hm : Present t m) (hk : (kk : ℕ) = k.length) {r : ℕ} (hr : r < 2) :
    Present (Function.update t m ⟨z, b, nf, kk⟩) (2 * m + r) ↔ r < k.length := by
  have hm1 : 1 ≤ m := hm.1
  rw [present_child _ hm1 hr, Function.update_self, present_update t _ (by omega : m < 2 * m), ← hk]
  exact and_iff_right hm

lemma pos_new (hm : Present t m) (hz : m = 1 → z = 0) :
    posOf (Function.update t m ⟨z, b, nf, kk⟩) m = posOf t (m / 2) + z := by
  have hm1 : 1 ≤ m := hm.1
  rcases eq_or_lt_of_le hm1 with h1 | h1
  · have e0 : posOf t (1 / 2) = 0 := by
      have : Nat.log2 (1 / 2) = 0 := by decide
      simp [posOf, this]
    rw [hz h1.symm, ← h1, posOf_one, e0, add_zero]
  · have h2 : 1 ≤ m / 2 := by omega
    have hmod : m % 2 < 2 := Nat.mod_lt _ two_pos
    have hdm : 2 * (m / 2) + m % 2 = m := Nat.div_add_mod m 2
    have := posOf_child (Function.update t m ⟨z, b, nf, kk⟩) h2 hmod
    rw [hdm, Function.update_self, posOf_update t _ (by omega : m / 2 < m)] at this
    exact this

lemma done_step (hm : Present t m) (hz : m = 1 → z = 0) :
    doneT (Function.update t m ⟨z, b, nf, kk⟩) (newE e m k) (m + 1)
      = ⟨e m, posOf t (m / 2) + z, b⟩ :: doneT t e m := by
  have hm1 : 1 ≤ m := hm.1
  set t' := Function.update t m ⟨z, b, nf, kk⟩ with ht'
  have hr : List.range' 1 (m + 1 - 1) = List.range' 1 (m - 1) ++ [m] := by
    conv_lhs => rw [show m + 1 - 1 = (m - 1) + 1 by omega]
    rw [List.range'_1_concat, show 1 + (m - 1) = m by omega]
  have hp : Present t' m := (present_update t _ (by omega : m < 2 * m)).2 hm
  have hf : (List.range' 1 (m - 1)).filter (fun j => decide (Present t' j))
      = (List.range' 1 (m - 1)).filter fun j => decide (Present t j) := by
    refine List.filter_congr fun j hj => ?_
    rw [List.mem_range'_1] at hj
    exact decide_eq_decide.2 (present_update t _ (by omega : j < 2 * m))
  have hl : [m].filter (fun j => decide (Present t' j)) = [m] := by simp [hp]
  unfold doneT
  rw [hr, List.filter_append, hf, hl, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.map_cons]
  congr 1
  · rw [newE, ite_eq_right (by omega : ¬ 2 * m ≤ m), ht', pos_new hm hz, Function.update_self]
  · refine List.map_congr_left fun j hj => ?_
    rw [List.mem_reverse, List.mem_filter, List.mem_range'_1] at hj
    have hj' : j < m := by omega
    rw [newE, ite_eq_right (by omega : ¬ 2 * m ≤ j), ht', posOf_update t _ hj',
      Function.update_of_ne hj'.ne]

lemma pend_step (hm : Present t m) (hz : m = 1 → z = 0) (hk : (kk : ℕ) = k.length)
    (hks : k.Sublist (List.range 2)) :
    pendT (Function.update t m ⟨z, b, nf, kk⟩) (newE e m k) (m + 1) (m + 1)
      = pendT t e (m + 1) (m - 1) ++ born (e m) (posOf t (m / 2) + z) k := by
  have hm1 : 1 ≤ m := hm.1
  have p0 := (present_new (z := z) (b := b) (nf := nf) hm hk (r := 0) two_pos)
  have p1 := (present_new (z := z) (b := b) (nf := nf) hm hk (r := 1) one_lt_two)
  have px := pos_new (b := b) (nf := nf) (kk := kk) hm hz
  rw [add_zero] at p0
  unfold pendT
  rw [range_waiting hm1, List.filter_append, List.map_append]
  congr 1
  · have hf : (List.range' (m + 1) (m - 1)).filter
          (fun j => decide (Present (Function.update t m ⟨z, b, nf, kk⟩) j))
        = (List.range' (m + 1) (m - 1)).filter fun j => decide (Present t j) := by
      refine List.filter_congr fun j hj => ?_
      rw [List.mem_range'_1] at hj
      exact decide_eq_decide.2 (present_update t _ (by omega : j < 2 * m))
    rw [hf]
    refine List.map_congr_left fun j hj => ?_
    rw [List.mem_filter, List.mem_range'_1] at hj
    rw [newE, ite_eq_right (by omega : ¬ 2 * m ≤ j),
      posOf_update t _ (by omega : j / 2 < m)]
  · have d0 : 2 * m / 2 = m := by omega
    have d1 : (2 * m + 1) / 2 = m := by omega
    have s0 : 2 * m - 2 * m = 0 := by omega
    have s1 : 2 * m + 1 - 2 * m = 1 := by omega
    rcases sublist_two hks with rfl | rfl | rfl | rfl <;>
      simp [p0, p1, born, newE, d0, d1, s1, px]

lemma tracks_step (hT : Tracks t e m) (hm : Present t m) (hk : (kk : ℕ) = k.length)
    (hks : k.Sublist (List.range 2)) :
    Tracks (Function.update t m ⟨z, b, nf, kk⟩) (newE e m k) (m + 1) := by
  have hm1 : 1 ≤ m := hm.1
  set t' := Function.update t m ⟨z, b, nf, kk⟩ with ht'
  have hk2 : k.length ≤ 2 := by simpa using hks.length_le
  have split : ∀ j, Present t' j → j < 2 * (m + 1) →
      (Present t j ∧ j < 2 * m ∧ newE e m k j = e j) ∨ ∃ r < k.length, j = 2 * m + r := by
    intro j hj hjm
    by_cases h : j < 2 * m
    · exact Or.inl ⟨(present_update t _ h).1 hj, h, ite_eq_right (by omega)⟩
    · obtain ⟨r, hr, rfl⟩ : ∃ r < 2, j = 2 * m + r := ⟨j - 2 * m, by omega, by omega⟩
      exact Or.inr ⟨r, (present_new hm hk hr).1 hj, rfl⟩
  have word : ∀ r, r < k.length → newE e m k (2 * m + r) = e m ++ [Fin.ofNat 2 (k.getD r 0)] := by
    intro r _
    rw [newE, ite_eq_left (by omega : 2 * m ≤ 2 * m + r), show 2 * m + r - 2 * m = r by omega]
  have child : ∀ r, r < k.length → addr (2 * m + r) = addr m ++ [Fin.ofNat 2 r] :=
    fun r hr => addr_child hm1 (by omega)
  have elen : ∀ j, Present t j → j < 2 * m → e m <+: e j → (e j).length ≤ (e m).length := by
    intro j hj hjm H
    have := not_below hm1 hj.1 hjm ((hT.pre m j hm hj (by omega) hjm).1 H)
    rwa [hT.len j hj hjm, hT.len m hm (by omega)]
  constructor
  · intro j hj hjm
    rcases split j hj hjm with ⟨hp, h, ej⟩ | ⟨r, hr, rfl⟩
    · rw [ej]
      exact hT.len j hp h
    · rw [word r hr, child r hr, List.length_append, List.length_append,
        hT.len m hm (by omega)]
      rfl
  · intro i j hi hj him hjm
    rcases split i hi him with ⟨hp, h, ei⟩ | ⟨r, hr, rfl⟩ <;>
      rcases split j hj hjm with ⟨hq, h', ej⟩ | ⟨r', hr', rfl⟩
    · rw [ei, ej]
      exact hT.pre i j hp hq h h'
    · rw [ei, word r' hr', child r' hr', List.prefix_concat_iff, List.prefix_concat_iff]
      have n1 : e i ≠ e m ++ [Fin.ofNat 2 (k.getD r' 0)] := by
        intro H
        have := elen i hp h (H ▸ List.prefix_append _ _)
        rw [H] at this
        simp at this
      have n2 : addr i ≠ addr m ++ [Fin.ofNat 2 r'] := by
        intro H
        have := not_below hm1 hp.1 h (H ▸ List.prefix_append _ _)
        rw [H] at this
        simp at this
      rw [or_iff_right n1, or_iff_right n2]
      exact hT.pre i m hp hm h (by omega)
    · rw [ej, word r hr, child r hr]
      refine iff_of_false (fun H => ?_) fun H => ?_
      · have h1 := elen j hq h' ((List.prefix_append _ _).trans H)
        have h2 := H.length_le
        simp at h2
        omega
      · have h1 := not_below hm1 hq.1 h' ((List.prefix_append _ _).trans H)
        have h2 := H.length_le
        simp at h2
        omega
    · rw [word r hr, word r' hr', child r hr, child r' hr', List.prefix_append_right_inj,
        List.prefix_append_right_inj]
      have one : ∀ x y : Fin 2, [x] <+: [y] ↔ x = y := by
        intro x y
        simp [List.cons_prefix_cons]
      rw [one, one]
      rcases sublist_two hks with rfl | rfl | rfl | rfl <;> simp at hr hr'
      · subst hr hr'
        exact iff_of_true rfl rfl
      · subst hr hr'
        exact iff_of_true rfl rfl
      · interval_cases r <;> interval_cases r' <;> decide

end Step

end Link
end StageB
end ArwLongrange
