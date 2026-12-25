import StoredChipsShape.FrozenLegalLists

/-!
`PairOccasion` (S l.399-401). A pair of neighbours that is visited and ends empty has an occasion: a
jump from the pair while it holds one particle. At the first occasion the jumping site `a` holds one
particle and the other site `o` none. If the particle goes to `o` and `o` is frozen, or has the
height `1` after this arrival, then nothing jumps any more and the particle stays.
-/

open ArwMonotonicity ArwDensity ArwStacks
open scoped Classical
open HeightStacks.Threshold HeightStacks.Threshold.TwoStage

namespace HeightStacks.Shape

variable {d B k : ℕ} {V : Finset (Site d)} {t : Site d → ℕ} {e : DirSt d}
  {b : Site d → ℕ → Fin (B + 1)} {rk : Site d → ℕ} {i j : Site d}

/-- At an occasion the jumping site holds one particle and has the height `0`; the other site is
empty. -/
theorem Occasion.present (hb : FromZero b) {w : List (Site d)} {a o : Site d}
    (hao : a = i ∧ o = j ∨ a = j ∧ o = i) (hw : FrozenLegal k V t e b w)
    (h : Occasion k V t e b rk i j w a) :
    presentAfter V t e w a = 1 ∧ presentAfter V t e w o = 0 ∧
      (b a (arrAfter V t e w a) : ℕ) = 0 ∧ (b o (arrAfter V t e w o) : ℕ) = 0 := by
  have h1 := h.2.1.1.height_lt hb
  have h2 := hw.height_le hb o
  have h3 : presentAfter V t e w a + presentAfter V t e w o = 1 := by
    have h4 := h.2.2
    rcases hao with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h4
    · rwa [add_comm]
  omega

/-- The good step: after it no site may jump, and the pair holds one particle. -/
theorem Occasion.good_step (hb : FromZero b) {w : List (Site d)} {a o : Site d}
    (hao : a = i ∧ o = j ∨ a = j ∧ o = i) (hij : i ≠ j) (hlast : PairLast V rk i j)
    (hw : Follows k V t e b rk w) (h : Occasion k V t e b rk i j w a)
    (hdir : nbr a (e a (w.count a)) = o)
    (hgood : w.count o = k ∨ (b o (arrAfter V t e w o + 1) : ℕ) = 1) :
    Follows k V t e b rk (w ++ [a]) ∧ FrozenStable k V t e b (w ++ [a]) ∧
      presentAfter V t e (w ++ [a]) i + presentAfter V t e (w ++ [a]) j = 1 := by
  obtain ⟨p1, p2, p3, p4⟩ := h.present hb hao hw.legal
  have hne : o ≠ a := by
    rcases hao with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hij.symm
    · exact hij
  have haV : a ∈ V := h.2.1.1.1
  have harr : ∀ y, y ≠ o → arrAfter V t e (w ++ [a]) y = arrAfter V t e w y := fun y hy => by
    rw [arrAfter_snoc t e w haV, hdir, ite_eq_right (Ne.symm hy), add_zero]
  have hcount : ∀ y, y ≠ a → (w ++ [a]).count y = w.count y := fun y hy => by
    rw [count_snoc, ite_eq_right hy, add_zero]
  refine ⟨follows_snoc.2 ⟨hw, h.2.1⟩, fun y hy => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := lt_min_iff.1 hy.2
    by_cases hya : y = a
    · subst hya
      rw [harr y (Ne.symm hne), count_snoc, ite_eq_left rfl] at h1
      have h3 := present_eq (V := V) (t := t) (e := e) hb w y
      omega
    rw [hcount y hya] at h1 h2
    by_cases hyo : y = o
    · subst hyo
      rcases hgood with hg | hg
      · omega
      · rw [arrAfter_snoc t e w haV, hdir, ite_eq_left rfl] at h1
        have h3 := needed_add_height (hb y).1 (hb y).2 (arrAfter V t e w y + 1)
        unfold presentAfter at p2
        omega
    · rw [harr y hyo] at h1
      have h3 := h.2.1.2 y ⟨hy.1, lt_min h1 h2⟩
      rcases hao with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (hlast y hy.1 hya hyo).1 (not_lt.2 h3)
      · exact absurd (hlast y hy.1 hyo hya).2 (not_lt.2 h3)
  · have h1 : presentAfter V t e (w ++ [a]) a = 0 := by
      rw [presentAfter_snoc t e w haV, hdir, ite_eq_right hne, ite_eq_left rfl, p1]
      norm_num
    have h2 : presentAfter V t e (w ++ [a]) o = 1 := by
      rw [presentAfter_snoc t e w haV, hdir, ite_eq_left rfl, ite_eq_right hne, p2]
      norm_num
    rcases hao with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- A list in the order of the rank, with a jump from the pair and with the pair empty at its end,
has an occasion. -/
theorem exists_occasion (hb : FromZero b) (hij : i ≠ j) {w : List (Site d)}
    (hw : Follows k V t e b rk w) (hu : 0 < w.count i ∨ 0 < w.count j)
    (h0 : presentAfter V t e w i + presentAfter V t e w j = 0) :
    ∃ n < w.length, ∃ a, Occasion k V t e b rk i j (w.take n) a := by
  induction w using List.reverseRecOn with
  | nil => simp at hu
  | append_singleton p a ih =>
    obtain ⟨hp, ha⟩ := follows_snoc.1 hw
    have hi := hp.legal.height_le hb i
    have hj := hp.legal.height_le hb j
    have hs := ha.1.height_lt hb
    rw [presentAfter_snoc t e p ha.1.1, presentAfter_snoc t e p ha.1.1] at h0
    by_cases hap : a = i ∨ a = j
    · refine ⟨p.length, by simp, a, ?_⟩
      rw [List.take_left]
      refine ⟨hap, ha, ?_⟩
      rcases hap with rfl | rfl
      · rw [ite_eq_left (rfl : a = a), ite_eq_right hij.symm] at h0
        split_ifs at h0 <;> omega
      · rw [ite_eq_left (rfl : a = a), ite_eq_right hij] at h0
        split_ifs at h0 <;> omega
    · obtain ⟨hai, haj⟩ := not_or.1 hap
      rw [ite_eq_right (Ne.symm hai), ite_eq_right (Ne.symm haj)] at h0
      have h1 : presentAfter V t e p i + presentAfter V t e p j = 0 := by
        split_ifs at h0 <;> omega
      rw [count_snoc, count_snoc, ite_eq_right (Ne.symm hai), ite_eq_right (Ne.symm haj)] at hu
      obtain ⟨n, hn, c, hc⟩ := ih hp hu h1
      refine ⟨n, by rw [List.length_append]; omega, c, ?_⟩
      rwa [List.take_append_of_le_length hn.le]

/-- If there is an occasion, there is a first one. -/
theorem exists_firstAt {w : List (Site d)} (hw : Follows k V t e b rk w)
    (h : ∃ n < w.length, ∃ a, Occasion k V t e b rk i j (w.take n) a) :
    ∃ w' a, FirstAt k V t e b rk i j w' a := by
  obtain ⟨hn, a, ha⟩ := Nat.find_spec h
  refine ⟨w.take (Nat.find h), a, hw.take _, ha, fun m hm c hc => ?_⟩
  rw [List.length_take] at hm
  have hm' : m < Nat.find h := by omega
  rw [List.take_take, min_eq_left hm'.le] at hc
  exact Nat.find_min h hm' ⟨by omega, c, hc⟩

theorem pairOccasion_holds : FrozenProcessFacts → RankedOrder → PairOccasion := by
  intro hA hB R d _ k V t i hi j hj rk hadj hinj hlast e b hb
  have hij : i ≠ j := Adj.ne_sites hadj
  have hends := (hA R d k).1 V t e b
  refine ⟨fun hvis h1 h2 => ?_, fun w a o hao hw => ?_⟩
  · obtain ⟨w, hw, hst⟩ := ((hB R d k V t i hi j hj rk hij hinj hlast).2 e b).1
    have hc := hends.2.2.2.2.2.1 w hw.legal hst
    obtain ⟨-, a2, a3⟩ := frozen_of_counts hc hi
    obtain ⟨-, b2, b3⟩ := frozen_of_counts hc hj
    rw [a2, b2] at hvis
    rw [a3] at h1
    rw [b3] at h2
    refine exists_firstAt hw (exists_occasion hb hij hw ?_ (by omega))
    unfold presentAfter at h1 h2
    omega
  · obtain ⟨p1, p2, -, p4⟩ := hw.2.1.present hb hao hw.1.legal
    refine ⟨p1, p2, p4, fun hdir hgood => ?_⟩
    obtain ⟨q1, q2, q3⟩ := hw.2.1.good_step hb hao hij hlast hw.1 hdir hgood
    refine ⟨q1, q2, ?_⟩
    have hc := hends.2.2.2.2.2.1 _ q1.legal q2
    rw [(frozen_of_counts hc hi).2.2, (frozen_of_counts hc hj).2.2, q3]

end HeightStacks.Shape
