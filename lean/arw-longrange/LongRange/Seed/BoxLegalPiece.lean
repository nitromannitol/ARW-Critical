/-
The trials in breadth first order are a legal comparison. If the range is finite, a finite legal
list leaves every site stable. Along the boxes in breadth first order every jump which a trial uses
is made by that list, so every entered box has its entrance delivered. The entrances of different
boxes are different points, among the seed and the finitely many destinations of the list; hence
only finitely many boxes are entered.

Text: line 167.
-/
import LongRange.Seed.BoxCountPiece
import LongRange.Seed.BoxQueuePiece
import LongRange.Model.LeaveOftenPiece
import LongRange.WalkMassPiece

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwLongrange.StageB

namespace BoxLegal

variable {d : ℕ}

lemma central_half {M : ℕ} (hM : Odd M) {e : Site d} (he : e ∈ central d M) (q : Fin d) :
    2 * |e q| < (M : ℤ) := by
  have h := central_abs he q
  have := hM.pos
  omega

/-- After `n` boxes: the jumps used so far are made by the list, and every entered box has its
entrance delivered. -/
lemma queue_inv (d k : ℕ) (α c : ℝ) (ζ : Source d)
    (hinf : ∀ x, {j : ℕ | ζ.1.2 x j ≠ none}.Infinite) (l : List (Site d))
    (hl : Stable ζ.1.1 ζ.1.2 l) (n : ℕ) :
    ∃ (U : Finset (Site d × ℕ)) (P : Finset (Site d)), Real ζ.1.2 l U ∧
      (∀ p ∈ U, boxIndex (boxSide d k α) p.1 ∈ P) ∧ (boxQueue d k α c ζ n).2.Nodup ∧
      (∀ i ∈ (boxQueue d k α c ζ n).2, i ∉ P) ∧
      (∀ i, i ∈ (boxQueue d k α c ζ n).2 ∨ i ∈ P → (boxQueue d k α c ζ n).1 i ≠ none) ∧
      ∀ i e, (boxQueue d k α c ζ n).1 i = some e →
        e ∈ central d (boxSide d k α) ∧ (i = 0 → e = 0) ∧
          Delivered (boxSide d k α) ζ.1.2 U i e := by
  classical
  have hodd : Odd (boxSide d k α) := ⟨_, rfl⟩
  set M := boxSide d k α with hM
  have h00 : (boxQueue d k α c ζ 0).1 0 = some 0 := by
    change Function.update (fun _ : Site d => (none : Option (Site d))) 0 (some 0) 0 = some 0
    rw [Function.update_self]
  induction n with
  | zero =>
    have hent : ∀ i e : Site d, (boxQueue d k α c ζ 0).1 i = some e → i = 0 ∧ e = 0 := by
      intro i e h
      change Function.update (fun _ : Site d => (none : Option (Site d))) 0 (some 0) i = some e at h
      by_cases hi : i = 0
      · rw [hi, Function.update_self] at h
        exact ⟨hi, (Option.some_injective _ h).symm⟩
      · rw [Function.update_of_ne hi] at h
        exact absurd h (by simp)
    have hq : (boxQueue d k α c ζ 0).2 = [0] := rfl
    refine ⟨∅, ∅, by simp [Real], by simp, ?_, by simp, fun i hi => ?_, fun i e h => ?_⟩
    · rw [hq]
      exact List.nodup_singleton _
    · change i ∈ (boxQueue d k α c ζ 0).2 ∨ i ∈ (∅ : Finset (Site d)) at hi
      rw [hq, List.mem_singleton] at hi
      rcases hi with rfl | hi
      · rw [h00]
        exact Option.some_ne_none _
      · exact absurd hi (Finset.notMem_empty _)
    · obtain ⟨rfl, rfl⟩ := hent i e h
      refine ⟨?_, fun _ => rfl, ?_⟩
      · exact Fintype.mem_piFinset.2 fun _ => Finset.mem_Icc.2 (by simp; omega)
      · simp [Delivered]
  | succ n ih =>
    obtain ⟨U, P, hreal, hbox, hnd, hnP, hne, hent⟩ := ih
    have h0 : (boxQueue d k α c ζ n).1 0 ≠ none := by
      rw [entrance_mono d k α c ζ (Nat.zero_le n) h00]
      exact Option.some_ne_none _
    simp only [boxQueue_succ]
    generalize boxQueue d k α c ζ n = s at hnd hnP hne hent h0 ⊢
    obtain ⟨ent, _ | ⟨i, rest⟩⟩ := s
    · exact ⟨U, P, hreal, hbox, hnd, hnP, hne, hent⟩
    change (i :: rest).Nodup at hnd
    change ∀ j ∈ i :: rest, j ∉ P at hnP
    change ∀ j, j ∈ i :: rest ∨ j ∈ P → ent j ≠ none at hne
    change ∀ j e, ent j = some e → e ∈ central d M ∧ (j = 0 → e = 0) ∧ Delivered M ζ.1.2 U j e
      at hent
    change ent 0 ≠ none at h0
    have hi : ent i ≠ none := hne i (Or.inl List.mem_cons_self)
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hi
    have hgetD : (ent i).getD 0 = e := by rw [he]; rfl
    obtain ⟨hec, he0, hdel⟩ := hent i e he
    obtain ⟨new, h2, hndn, hold, hnew, hfresh, hval, -⟩ := step_spec d k α c ζ ent i rest
    rw [hgetD] at hval
    set done := (trial d k α c i e ζ).1.1 with hdone
    set W := used M i e ζ.1.1 ζ.1.2 done with hW
    set U' := if trialOpen d k α c i e ζ then U ∪ W else U with hU'
    have hUU : U ⊆ U' := by
      rw [hU']
      split
      · exact Finset.subset_union_left
      · exact Finset.Subset.refl _
    have hWbox : ∀ p ∈ W, boxIndex M p.1 = i := by
      intro p hp
      obtain ⟨y, hy, hp⟩ := Finset.mem_biUnion.1 hp
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
      exact trial_local d k α c i e hec ζ _ le_rfl y
        (List.mem_append_left _ (List.mem_toFinset.1 hy))
    have hWreal : Real ζ.1.2 l W :=
      trial_real d k α c i e hec he0 ζ hinf l hl U hreal
        (fun p hp h => hnP i List.mem_cons_self (h ▸ hbox p hp)) hdel _ le_rfl
    refine ⟨U', insert i P, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hU']
      split
      · intro p hp
        rcases Finset.mem_union.1 hp with hp | hp
        exacts [hreal p hp, hWreal p hp]
      · exact hreal
    · intro p hp
      rw [hU'] at hp
      have hold' : p ∈ U → boxIndex M p.1 ∈ insert i P := fun hp =>
        Finset.mem_insert_of_mem (hbox p hp)
      split at hp
      · rcases Finset.mem_union.1 hp with hp | hp
        · exact hold' hp
        · exact Finset.mem_insert.2 (Or.inl (hWbox p hp))
      · exact hold' hp
    · rw [h2]
      refine List.Nodup.append (List.nodup_cons.1 hnd).2 hndn fun j hj hj' => ?_
      exact (hold j (hne j (Or.inl (List.mem_cons_of_mem _ hj)))).2 hj'
    · intro j hj hjP
      rw [h2] at hj
      rcases List.mem_append.1 hj with hj | hj
      · rcases Finset.mem_insert.1 hjP with rfl | hjP
        · exact (List.nodup_cons.1 hnd).1 hj
        · exact hnP j (List.mem_cons_of_mem _ hj) hjP
      · have hjn : ent j = none := by
          by_contra h
          exact (hold j h).2 hj
        rcases Finset.mem_insert.1 hjP with rfl | hjP
        · exact hi hjn
        · exact hne j (Or.inr hjP) hjn
    · intro j hj
      have old : ent j ≠ none → (queueStep d k α c ζ (ent, i :: rest)).1 j ≠ none := fun h => by
        rw [(hold j h).1]
        exact h
      rcases hj with hj | hj
      · rw [h2] at hj
        rcases List.mem_append.1 hj with hj | hj
        · exact old (hne j (Or.inl (List.mem_cons_of_mem _ hj)))
        · exact hnew j hj
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact old hi
        · exact old (hne j (Or.inr hj))
    · intro j e' hj
      by_cases hjn : ent j = none
      swap
      · rw [(hold j hjn).1] at hj
        obtain ⟨a1, a2, a3⟩ := hent j e' hj
        refine ⟨a1, a2, a3.trans (Nat.add_le_add_left (Finset.card_le_card
          (Finset.filter_subset_filter _ hUU)) _)⟩
      rcases hval j e' hj with h | ⟨hopen, n, hn, hj1, he1⟩
      · rw [hjn] at h
        exact absurd h (by simp)
      have hmem : jumpOf d k α c ζ i e n ∈ (trial d k α c i e ζ).2 := by
        have hlt : n < (trial d k α c i e ζ).2.length := lt_of_lt_of_le hn hopen.2
        rw [jumpOf, List.getD_eq_getElem _ _ hlt]
        exact List.getElem_mem hlt
      obtain ⟨-, hlong, -⟩ := trial_inv d k α c i e hec ζ (seedL d k α)
      obtain ⟨hj0, hjc⟩ := hlong _ hmem
      set jb := jumpOf d k α c ζ i e n with hjb
      rw [← he1] at hjc
      refine ⟨hjc, fun h => absurd (h ▸ hjn) h0, ?_⟩
      have hz : (M : ℤ) • j + e' = (M : ℤ) • (i + jb.1) + jb.2 := by rw [hj1, he1]
      have hzne : (M : ℤ) • j + e' ≠ (M : ℤ) • i + e := by
        intro h
        have h1 := congrArg (boxIndex M) h
        rw [boxIndex_add hodd j e' (central_half hodd hjc),
          boxIndex_add hodd i e (central_half hodd hec), hj1] at h1
        exact hj0 (by simpa using h1)
      have hcnt := trial_count d k α c i e ζ (seedL d k α) ((M : ℤ) • j + e')
      have hmem' : (M : ℤ) • j + e' ∈ (trial d k α c i e ζ).2.map
          fun jb => (M : ℤ) • (i + jb.1) + jb.2 :=
        List.mem_map.2 ⟨jb, hmem, hz.symm⟩
      have h1 := List.count_pos_iff.2 hmem'
      dsimp only at hcnt
      rw [← hM] at hcnt
      change _ + List.count _ ((trial d k α c i e ζ).2.map _)
        ≤ _ + (Finset.filter _ (used M i e ζ.1.1 ζ.1.2 done)).card at hcnt
      rw [← hW, ite_eq_right hzne, zero_add] at hcnt
      have hsub : W ⊆ U' := by
        rw [hU', ite_eq_left hopen]
        exact Finset.subset_union_right
      have hcard := Finset.card_le_card
        (Finset.filter_subset_filter (fun p => dest ζ.1.2 p = (M : ℤ) • j + e') hsub)
      unfold Delivered
      omega

end BoxLegal

open BoxLegal in
/-- **The trials in breadth first order are a legal comparison**: infinitely many boxes reached
through open boxes give an infinite range. -/
theorem BoxLegalPiece_holds : BoxLegalPiece := by
  intro d hd
  refine ⟨1, one_pos, fun c _ lam hlam k _ => ⟨1 / 4, by norm_num, fun α hα r hr => ?_⟩⟩
  have hleave := LeaveOftenPiece_holds WalkMassPiece_holds d lam α r hd hlam hα hr
  obtain ⟨-, c₁, C₁, -, -, h⟩ := WalkMassPiece_holds d hd
  obtain ⟨-, -, hstep, hsum⟩ := h α hα
  have : IsProbabilityMeasure (stepLaw d α) :=
    Short.StepLawFacts.prob α (fun x => (hstep x).1) hsum
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hsrc : ∀ᵐ ζ ∂sourceLaw d lam α r, ∀ (W : Finset (Site d)), ∀ x ∈ W,
      {j : ℕ | ∃ y, ζ.1.2 x j = some y ∧ x + y ∉ W}.Infinite :=
    (Measure.quasiMeasurePreserving_fst).ae hleave
  filter_upwards [hsrc] with ζ hζ hreach
  classical
  by_contra hR
  obtain ⟨l, hl⟩ := exists_stable ζ.1.1 ζ.1.2 hζ hR
  have hinf : ∀ x, {j : ℕ | ζ.1.2 x j ≠ none}.Infinite := fun x =>
    (hζ {x} x (Finset.mem_singleton_self x)).mono (by
      rintro j ⟨y, e, -⟩
      simp [e])
  set M := boxSide d k α with hM
  have hodd : Odd M := ⟨_, rfl⟩
  set F : Finset (Site d) := insert 0 (l.toFinset.biUnion fun y =>
    (Finset.range (l.count y)).image fun j => y + (ζ.1.2 y j).getD 0) with hF
  have key : ∀ i, Relation.ReflTransGen
      (coarseEdge (seedEmit d k α) (coarseOut d k α c ζ)) 0 i →
      boxEntrance d k α c ζ i ∈ central d M ∧ (M : ℤ) • i + boxEntrance d k α c ζ i ∈ F := by
    intro i hi
    obtain ⟨n, e, he⟩ := reach_entered d k α c ζ hi
    rw [boxEntrance_eq d k α c ζ he]
    obtain ⟨U, -, hreal, -, -, -, -, hent⟩ := queue_inv d k α c ζ hinf l hl n
    obtain ⟨hec, -, hdel⟩ := hent i e he
    refine ⟨hec, ?_⟩
    rw [hF, Finset.mem_insert]
    unfold Delivered at hdel
    by_cases h0 : (M : ℤ) • i + e = 0
    · exact Or.inl h0
    rw [← hM, ite_eq_right h0, zero_add] at hdel
    obtain ⟨p, hp⟩ := Finset.card_pos.1 hdel
    obtain ⟨hpU, hpz⟩ := Finset.mem_filter.1 hp
    have hlt := hreal p hpU
    rw [departures_ofSteps] at hlt
    have hn := Nat.nth_lt_of_lt_count hlt
    refine Or.inr (Finset.mem_biUnion.2 ⟨p.1, List.mem_toFinset.2
      (List.count_pos_iff.1 (lt_of_le_of_lt (Nat.zero_le _) hn)),
      Finset.mem_image.2 ⟨_, Finset.mem_range.2 hn, ?_⟩⟩)
    exact hpz
  refine hreach.2 (Set.Finite.of_finite_image
    (f := fun i => (M : ℤ) • i + boxEntrance d k α c ζ i) (F.finite_toSet.subset ?_) ?_)
  · rintro z ⟨i, hi, rfl⟩
    exact (key i hi).2
  · intro i hi j hj h
    have h' := congrArg (boxIndex M) h
    rwa [boxIndex_add hodd _ _ (central_half hodd (key i hi).1),
      boxIndex_add hodd _ _ (central_half hodd (key j hj).1)] at h'

end ArwLongrange.StageB
