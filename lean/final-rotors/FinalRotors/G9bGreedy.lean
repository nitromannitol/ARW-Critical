/-
Greedy selection of disjoint scale intervals.
-/
import FinalRotors.G9b

namespace FinalRotors

theorem greedy_holds : greedy := by
  intro B iv
  induction B using Finset.strongInduction with
  | _ B ih =>
    intro h
    rcases B.eq_empty_or_nonempty with rfl | ne
    · exact ⟨∅, by simp⟩
    obtain ⟨j, hj, longest⟩ := B.exists_max_image (fun k => (iv k).2 - (iv k).1) ne
    set apart : ℕ → Prop := fun k => (iv j).2 < (iv k).1 ∨ (iv k).2 < (iv j).1 with hapart
    have own : ¬ apart j := by
      have := (h j hj).1
      simp only [hapart]
      omega
    have rest : B.filter apart ⊂ B := Finset.filter_ssubset.2 ⟨j, hj, own⟩
    obtain ⟨T, sub, disj, card⟩ := ih _ rest fun k hk => h k (Finset.mem_filter.1 hk).1
    have jT : j ∉ T := fun hT => own (Finset.mem_filter.1 (sub hT)).2
    refine ⟨insert j T, Finset.insert_subset hj (sub.trans (Finset.filter_subset _ _)), ?_, ?_⟩
    · intro a ha b hb ab
      rcases Finset.mem_insert.1 ha with rfl | haT
      · rcases Finset.mem_insert.1 hb with rfl | hbT
        · exact absurd rfl ab
        · exact (Finset.mem_filter.1 (sub hbT)).2
      · rcases Finset.mem_insert.1 hb with rfl | hbT
        · exact ((Finset.mem_filter.1 (sub haT)).2).symm
        · exact disj a haT b hbT ab
    have near : B.filter (fun k => ¬ apart k) ⊆ Finset.Icc (iv j).1 ((iv j).2 + 2 * ((iv j).2 - (iv j).1)) := by
      intro k hk
      obtain ⟨kB, meet⟩ := Finset.mem_filter.1 hk
      have l := longest k kB
      have a := h k kB
      have b := h j hj
      simp only [hapart] at meet
      rw [Finset.mem_Icc]
      omega
    have few : (B.filter fun k => ¬ apart k).card ≤ 4 * ((iv j).2 - (iv j).1) := by
      have := (h j hj).1
      have le := Finset.card_le_card near
      rw [Nat.card_Icc] at le
      omega
    have split := Finset.card_filter_add_card_filter_not (s := B) apart
    rw [Finset.sum_insert jT]
    omega

end FinalRotors

#print axioms FinalRotors.greedy_holds
