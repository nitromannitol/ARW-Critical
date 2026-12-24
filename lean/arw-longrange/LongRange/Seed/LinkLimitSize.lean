/-
The queue never empties exactly if every depth is reached, and the size of the tree is the sum of
the counts at all depths.
-/
import LongRange.Seed.LinkLimitTree

open ArwMonotonicity
open scoped ENNReal

namespace ArwLongrange
namespace StageB
namespace LinkLimit

variable {d h : ℕ} {K : Set (Site d)} {ω : List (Fin 2) → Mark d}

/-! ## The queue -/

lemma length_done (n : ℕ) : ∀ u ∈ doneW (after K h n ω), u.length ≤ n := by
  induction n with
  | zero => simp [after, doneW]
  | succ n ih =>
    have hq := length_queue_keep (K := K) (h := h) ω n
    rw [after_succ]
    rcases e : after K h n ω with ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩
    · rw [e] at ih
      rw [exploreKeep_nil]
      exact fun u hu => (ih u hu).trans n.le_succ
    · rw [e] at ih hq
      rw [exploreKeep_cons]
      intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact (hq (_, x) List.mem_cons_self).trans n.le_succ
      · exact (ih u hu).trans n.le_succ

lemma length_done_eq (H : ∀ n, (after K h n ω).2 ≠ []) (n : ℕ) :
    (doneW (after K h n ω)).length = n := by
  induction n with
  | zero => simp [after, doneW]
  | succ n ih =>
    have := H n
    rw [after_succ]
    rcases e : after K h n ω with ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩
    · exact absurd (by rw [e]) this
    · rw [e] at ih
      rw [exploreKeep_cons]
      simpa [doneW] using ih

lemma done_nodup (n : ℕ) : (doneW (after K h n ω)).Nodup :=
  (inv n).1.sublist (List.sublist_append_left _ _)

/-- The queue never empties exactly if every depth is reached. -/
lemma queue_forever_iff :
    (∀ n, (after K h n ω).2 ≠ []) ↔ ∀ m, levelCount K h ω m ≠ 0 := by
  classical
  constructor
  · intro H m hm
    let T := (List.finite_length_lt (Fin 2) m).toFinset
    have sub : (doneW (after K h (T.card + 1) ω)).toFinset ⊆ T := by
      intro u hu
      rw [List.mem_toFinset] at hu
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      by_contra hlt
      exact levelCount_ne_mono (not_lt.1 hlt)
        ((levelCount_ne_zero _).2 ⟨u, rfl, _, hu⟩) hm
    have := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup (done_nodup _), length_done_eq H] at this
    omega
  · intro H n hn
    have stays : ∀ k, n ≤ k → after K h k ω = after K h n ω := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ k _ ih =>
        rw [after_succ, ih]
        rcases e : after K h n ω with ⟨done, q⟩
        rw [e] at hn
        obtain rfl : q = [] := hn
        rw [exploreKeep_nil]
    obtain ⟨u, hu, k, hk⟩ := (levelCount_ne_zero _).1 (H (n + 1))
    have hk' : u ∈ doneW (after K h n ω) := by
      rcases le_total n k with h1 | h1
      · rwa [stays k h1] at hk
      · exact done_mono h1 hk
    have := length_done n u hk'
    omega

/-! ## The size of the tree -/

lemma proc_of_queue (i : ℕ) : ∀ (n : ℕ) (a : List (Fin 2) × Site d),
    (after K h n ω).2[i]? = some a → Proc K h ω a.1 := by
  induction i with
  | zero =>
    intro n a ha
    refine ⟨n + 1, ?_⟩
    rw [after_succ]
    rcases e : after K h n ω with ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩
    · simp [e] at ha
    · rw [e] at ha
      obtain rfl : (w, x) = a := by simpa using ha
      rw [exploreKeep_cons]
      exact List.mem_cons_self
  | succ i ih =>
    intro n a ha
    refine ih (n + 1) a ?_
    rw [after_succ]
    rcases e : after K h n ω with ⟨done, _ | ⟨⟨w, x⟩, rest⟩⟩
    · simp [e] at ha
    · rw [e] at ha
      rw [exploreKeep_cons]
      rw [List.getElem?_cons_succ] at ha
      obtain ⟨hi, hv⟩ := List.getElem?_eq_some_iff.1 ha
      rw [List.getElem?_append_left hi]
      exact ha

lemma proc_of_mem (n : ℕ) : ∀ u ∈ allW (after K h n ω), Proc K h ω u := by
  intro u hu
  rcases List.mem_append.1 hu with h1 | h1
  · exact ⟨n, h1⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h1
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
    exact proc_of_queue i n a hi

lemma sizeAfter_eq (n : ℕ) : sizeAfter K h n ω = (allW (after K h n ω)).length := by
  simp [sizeAfter, allW]

/-- Finitely many processed words are processed by one time. -/
lemma exists_time (T : Finset (List (Fin 2))) (hT : ∀ u ∈ T, Proc K h ω u) :
    ∃ n : ℕ, T.card ≤ sizeAfter K h n ω := by
  classical
  have : ∃ n : ℕ, ∀ u ∈ T, u ∈ doneW (after K h n ω) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert a T _ ih =>
      obtain ⟨n, hn⟩ := ih fun u hu => hT u (Finset.mem_insert_of_mem hu)
      obtain ⟨k, hk⟩ := hT a (Finset.mem_insert_self _ _)
      refine ⟨max n k, fun u hu => ?_⟩
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact done_mono (le_max_right _ _) hk
      · exact done_mono (le_max_left _ _) (hn u hu)
  obtain ⟨n, hn⟩ := this
  refine ⟨n, ?_⟩
  rw [sizeAfter_eq]
  refine (Finset.card_le_card fun u hu => ?_).trans (List.toFinset_card_le _)
  rw [List.mem_toFinset]
  exact List.mem_append_left _ (hn u hu)

/-- Either the tree is infinite and every depth is reached, or it has `s` vertices and the counts
add up to `s`. -/
lemma tree_dichotomy :
    (treeJ K h ω = ⊤ ∧ ∀ m, levelCount K h ω m ≠ 0) ∨
    ∃ s N : ℕ, 1 ≤ s ∧ treeJ K h ω = ((s - 1 : ℕ) : ℕ∞) ∧
      ∀ n, N ≤ n → ∑ m ∈ Finset.range n, levelCount K h ω m = s := by
  classical
  by_cases hfin : {u | Proc K h ω u}.Finite
  · right
    obtain ⟨n₁, hn₁⟩ := exists_time (K := K) (h := h) (ω := ω) hfin.toFinset (by simp)
    have le : ∀ n, sizeAfter K h n ω ≤ hfin.toFinset.card := by
      intro n
      rw [sizeAfter_eq, ← List.toFinset_card_of_nodup (inv n).1]
      refine Finset.card_le_card fun u hu => ?_
      rw [Set.Finite.mem_toFinset]
      exact proc_of_mem n u (List.mem_toFinset.1 hu)
    refine ⟨hfin.toFinset.card, hfin.toFinset.sup List.length + 1, ?_, ?_, fun n hn => ?_⟩
    · have := le 0
      simpa [sizeAfter, after] using this
    · refine le_antisymm (iSup_le fun n => ?_)
        (le_iSup_of_le n₁ (ENat.natCast_le_natCast.2 ?_))
      · exact ENat.natCast_le_natCast.2 (Nat.sub_le_sub_right (le n) 1)
      · exact Nat.sub_le_sub_right hn₁ 1
    · rw [sum_levelCount_eq, ← Set.ncard_eq_toFinset_card _ hfin]
      congr 1
      ext u
      refine ⟨fun H => H.2, fun H => ⟨?_, H⟩⟩
      have : u.length ≤ hfin.toFinset.sup List.length :=
        Finset.le_sup (f := List.length) (hfin.mem_toFinset.2 H)
      omega
  · left
    have inf : {u | Proc K h ω u}.Infinite := hfin
    constructor
    · refine ENat.eq_top_iff_forall_ge.2 fun k => ?_
      obtain ⟨T, hT, hc⟩ := inf.exists_subset_card_eq (k + 1)
      obtain ⟨n, hn⟩ := exists_time T fun u hu => hT hu
      refine le_iSup_of_le n (ENat.natCast_le_natCast.2 ?_)
      omega
    · intro m hm
      refine hfin ((List.finite_length_lt (Fin 2) m).subset fun u hu => ?_)
      rw [Set.mem_ofPred_eq]
      by_contra hlt
      exact levelCount_ne_mono (not_lt.1 hlt) ((levelCount_ne_zero _).2 ⟨u, rfl, hu⟩) hm

end LinkLimit
end StageB
end ArwLongrange
