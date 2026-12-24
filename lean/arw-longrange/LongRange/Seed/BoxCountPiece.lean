/-
The count of one box trial: a site is visited at most as often as the entrance delivery and the jumps
used so far deliver to it, so every jump which the trial uses is made by the stable list.

Text: line 167.
-/
import LongRange.Seed.BoxTrialPiece

open ArwMonotonicity

namespace ArwLongrange.StageB.BoxLegal

variable {d : ℕ}

/-- The two parts of the emitted list reach a point no more often than all jumps do. -/
lemma count_filter_le {β γ : Type*} [DecidableEq γ] (L : List β) (p q : β → Bool) (f g h : β → γ)
    (hp : ∀ b ∈ L, p b = true → f b = h b) (hq : ∀ b ∈ L, q b = true → g b = h b)
    (hpq : ∀ b, p b = true → q b = false) (z : γ) :
    ((L.filter p).map f).count z + ((L.filter q).map g).count z
      ≤ L.countP (fun b => decide (h b = z)) := by
  induction L with
  | nil => simp
  | cons b L ih =>
    have ih := ih (fun c hc => hp c (List.mem_cons_of_mem _ hc))
      (fun c hc => hq c (List.mem_cons_of_mem _ hc))
    have hpb := hp b List.mem_cons_self
    have hqb := hq b List.mem_cons_self
    rcases h1 : p b with _ | _
    · rcases h2 : q b with _ | _
      · simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ite_false, List.countP_cons]
        omega
      · simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ite_false, ite_true,
          List.map_cons, List.count_cons, List.countP_cons, hqb h2, beq_iff_eq, decide_eq_true_eq]
        omega
    · simp only [List.filter_cons, h1, hpq b h1, Bool.false_eq_true, ite_false, ite_true,
        List.map_cons, List.count_cons, List.countP_cons, hpb h1, beq_iff_eq, decide_eq_true_eq]
      omega

/-- The jumps used after one more vertex. -/
lemma used_cons (M : ℕ) (i e : Site d) (a : Site d → Bool) (ins : Site d → ℕ → Step d)
    (done : List (Visit d)) (w : List (Fin 2)) (x : Site d) (new : Bool) :
    let n := (done.map Visit.pos).count x
    let first := gapCount (gapBit (ins x)) (trialBit M i e a x) n
    let K := gapCount (gapBit (ins x)) (trialBit M i e a x) (n + 1) - first
    let J := (Finset.range K).image fun t => (x, first + t)
    used M i e a ins (⟨w, x, new⟩ :: done) = used M i e a ins done ∪ J ∧
      Disjoint (used M i e a ins done) J := by
  intro n first K J
  have hK : first + K = gapCount (gapBit (ins x)) (trialBit M i e a x) (n + 1) := by
    refine Nat.add_sub_cancel' ?_
    have := gapCount_step (gapBit (ins x)) (trialBit M i e a x) n
    exact le_of_le_of_eq (Nat.le_add_right _ _) this.symm
  have mem : ∀ (l : List (Visit d)) (p : Site d × ℕ), p ∈ used M i e a ins l ↔
      p.2 < gapCount (gapBit (ins p.1)) (trialBit M i e a p.1) ((l.map Visit.pos).count p.1) := by
    intro l p
    simp only [used, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨y, -, j, hj, rfl⟩
      exact hj
    · intro h
      refine ⟨p.1, List.count_pos_iff.1 (Nat.pos_of_ne_zero fun h0 => ?_), p.2, h, rfl⟩
      rw [h0] at h
      simp [gapCount] at h
  have memJ : ∀ p : Site d × ℕ, p ∈ J ↔ p.1 = x ∧ first ≤ p.2 ∧ p.2 < first + K := by
    intro p
    simp only [J, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨rfl, by omega, by omega⟩
    · rintro ⟨rfl, h1, h2⟩
      exact ⟨p.2 - first, by omega, Prod.ext rfl (by simp only; omega)⟩
  have hc : ∀ y, ((⟨w, x, new⟩ :: done : List (Visit d)).map Visit.pos).count y
      = (done.map Visit.pos).count y + if x = y then 1 else 0 := by
    intro y
    simp [List.count_cons]
  refine ⟨?_, ?_⟩
  · ext p
    rw [Finset.mem_union, mem, mem, memJ, hc]
    by_cases h : x = p.1
    · rw [ite_eq_left h, ← h]
      change p.2 < gapCount (gapBit (ins x)) (trialBit M i e a x) (n + 1) ↔
        p.2 < first ∨ x = x ∧ first ≤ p.2 ∧ p.2 < first + K
      simp only [true_and]
      omega
    · rw [ite_eq_right h, add_zero]
      exact ⟨Or.inl, fun h' => h'.resolve_right fun h'' => h h''.1.symm⟩
  · rw [Finset.disjoint_left]
    intro p hp hJ
    rw [mem] at hp
    obtain ⟨h1, h2, -⟩ := (memJ p).1 hJ
    rw [h1] at hp
    change p.2 < first at hp
    omega

/-- A site is visited by the trial at most as often as the entrance and the used jumps deliver. -/
lemma trial_count (d k : ℕ) (α c : ℝ) (i e : Site d) (ζ : Source d) (t : ℕ) (z : Site d) :
    let M := boxSide d k α
    let s := (trialStep d k α c i e ζ)^[t] (start M i e)
    (s.1.1.map Visit.pos ++ s.1.2.map Prod.snd).count z
        + (s.2.map fun jb => (M : ℤ) • (i + jb.1) + jb.2).count z
      ≤ (if z = (M : ℤ) • i + e then 1 else 0)
        + ((used M i e ζ.1.1 ζ.1.2 s.1.1).filter fun p => dest ζ.1.2 p = z).card := by
  intro M
  induction t with
  | zero =>
    simp only [Function.iterate_zero, id_eq, start, used, List.map_nil, List.map_cons,
      List.nil_append, List.count_nil, add_zero, List.toFinset_nil, Finset.biUnion_empty,
      Finset.filter_empty, Finset.card_empty, List.count_singleton, beq_iff_eq]
    simp only [eq_comm (a := z), le_refl]
  | succ t ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    generalize (trialStep d k α c i e ζ)^[t] (start M i e) = s at ih ⊢
    obtain ⟨⟨done, queue⟩, l⟩ := s
    rcases queue with _ | ⟨⟨w, x⟩, rest⟩
    · exact ih
    obtain ⟨new, hstep⟩ := trialStep_cons d k α c i e ζ done w x rest l
    rw [hstep]
    obtain ⟨hu, hdis⟩ := used_cons M i e ζ.1.1 ζ.1.2 done w x new
    set first := gapCount (gapBit (ζ.1.2 x)) (trialBit M i e ζ.1.1 x)
      ((done.map Visit.pos).count x) with hfirst
    set K := gapCount (gapBit (ζ.1.2 x)) (trialBit M i e ζ.1.1 x)
      ((done.map Visit.pos).count x + 1) - first with hK
    have hJ : (((Finset.range K).image fun t' => (x, first + t')).filter
          fun p => dest ζ.1.2 p = z).card
        = (List.range K).countP fun t' => decide (x + gapDir (ζ.1.2 x) (first + t') = z) := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ (fun a b h => by
        simpa using h), List.countP_eq_length_filter]
      rfl
    have hout := count_filter_le (emitted d k α c i ζ w x first K)
      (fun p => decide (p.2.2.1 = 0)) (fun p => decide (p.2.2.1 = 1))
      (fun p => x + p.2.1) (fun p => (M : ℤ) • (i + p.2.2.2.1) + p.2.2.2.2)
      (fun p => x + p.2.1) (fun _ _ _ => rfl)
      (fun p hp _ => by
        obtain ⟨t', -, rfl⟩ := List.mem_map.1 hp
        exact stepKind_point)
      (fun p hp => by
        have h0 := of_decide_eq_true hp
        exact decide_eq_false (by rw [h0]; decide)) z
    have hcount : (emitted d k α c i ζ w x first K).countP (fun p => decide (x + p.2.1 = z))
        = (List.range K).countP fun t' => decide (x + gapDir (ζ.1.2 x) (first + t') = z) := by
      rw [emitted, List.countP_map]
      rfl
    rw [hcount] at hout
    simp only [hu, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdis), hJ]
    simp only [List.map_cons, List.map_append, List.map_map, List.count_append, List.count_cons,
      Function.comp_def, List.cons_append] at ih hout ⊢
    omega

/-- **Every jump which the trial uses is made by the list**, once the entrance has its delivery and
the jumps delivered from elsewhere are made by the list. -/
lemma trial_real (d k : ℕ) (α c : ℝ) (i e : Site d) (he : e ∈ central d (boxSide d k α))
    (h0 : i = 0 → e = 0) (ζ : Source d) (hinf : ∀ x, {j : ℕ | ζ.1.2 x j ≠ none}.Infinite)
    (l : List (Site d)) (hl : Stable ζ.1.1 ζ.1.2 l) (U : Finset (Site d × ℕ))
    (hU : Real ζ.1.2 l U) (hbox : ∀ p ∈ U, boxIndex (boxSide d k α) p.1 ≠ i)
    (hdel : Delivered (boxSide d k α) ζ.1.2 U i e) (t : ℕ) (ht : t ≤ seedL d k α) :
    Real ζ.1.2 l (used (boxSide d k α) i e ζ.1.1 ζ.1.2
      ((trialStep d k α c i e ζ)^[t] (start (boxSide d k α) i e)).1.1) := by
  set M := boxSide d k α with hM
  induction t with
  | zero => simp [Real, used, start]
  | succ t ih =>
    have ih := ih (by omega)
    have hcnt := trial_count d k α c i e ζ t
    have hloc := trial_local d k α c i e he ζ t (by omega)
    rw [Function.iterate_succ_apply']
    dsimp only at hcnt hloc
    rw [← hM] at hcnt hloc
    generalize (trialStep d k α c i e ζ)^[t] (start M i e) = s at ih hcnt hloc ⊢
    obtain ⟨⟨done, queue⟩, ll⟩ := s
    rcases queue with _ | ⟨⟨w, x⟩, rest⟩
    · exact ih
    obtain ⟨new, hstep⟩ := trialStep_cons d k α c i e ζ done w x rest ll
    rw [hstep]
    obtain ⟨hu, -⟩ := used_cons M i e ζ.1.1 ζ.1.2 done w x new
    rw [hu]
    intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · exact ih p hp
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 hp
    rw [Finset.mem_range] at ht'
    set n := (done.map Visit.pos).count x with hn
    have hxi : boxIndex M x = i := hloc x (by simp)
    -- the jumps from elsewhere and the used jumps are different jumps of the list
    set V := used M i e ζ.1.1 ζ.1.2 done with hV
    have hVbox : ∀ q ∈ V, boxIndex M q.1 = i := by
      intro q hq
      obtain ⟨y, hy, hq⟩ := Finset.mem_biUnion.1 hq
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      exact hloc y (List.mem_append_left _ (List.mem_toFinset.1 hy))
    have hdis : Disjoint U V := Finset.disjoint_left.2 fun q hq hq' => hbox q hq (hVbox q hq')
    have hsum := card_dest_le hinf (l := l) (U := U ∪ V) (fun q hq => by
      rcases Finset.mem_union.1 hq with h | h
      · exact hU q h
      · exact ih q h) x
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hdis)] at hsum
    have hc := hcnt x
    dsimp only at hc
    have h1 : n + 1 ≤ ((done.map Visit.pos) ++ ((w, x) :: rest).map Prod.snd).count x := by
      rw [List.count_append, List.map_cons, List.count_cons_self]
      omega
    have hN : n + 1 ≤ (if x = 0 then 1 else 0) + arrivals (ofSteps ζ.1.2) l x := by
      by_cases hx : x = (M : ℤ) • i + e
      · rw [ite_eq_left hx] at hc
        unfold Delivered at hdel
        rw [← hx] at hdel
        omega
      · rw [ite_eq_right hx] at hc
        omega
    have hbit : trialBit M i e ζ.1.1 x = true → Function.update ζ.1.1 0 false x = true := by
      unfold trialBit
      by_cases hx : x = (M : ℤ) • i + e
      · simp [hx]
      rw [ite_eq_right hx]
      intro h
      rw [Function.update_of_ne ?_]
      · exact h
      rintro rfl
      have hz : boxIndex M (0 : Site d) = 0 := by
        have := boxIndex_add (M := M) ⟨_, rfl⟩ (0 : Site d) 0 (fun _ => by
          simp only [Pi.zero_apply, abs_zero, mul_zero]
          exact_mod_cast (show Odd M from ⟨_, rfl⟩).pos)
        simpa using this
      have hi : i = 0 := hxi.symm.trans hz
      exact hx (by rw [hi, h0 hi]; simp)
    have hG := (GapCountPiece_holds RunPiece_holds).1
    have hmono : Monotone (gapCount (gapBit (ζ.1.2 x)) (Function.update ζ.1.1 0 false x)) :=
      monotone_nat_of_le_succ fun m => (hG _ _ m).1
    have hle : gapCount (gapBit (ζ.1.2 x)) (trialBit M i e ζ.1.1 x) (n + 1)
        ≤ gapCount (gapBit (ζ.1.2 x)) (Function.update ζ.1.1 0 false x) (n + 1) := by
      rcases ha : trialBit M i e ζ.1.1 x with _ | _
      · rcases Function.update ζ.1.1 0 false x with _ | _
        · exact le_rfl
        · exact (hG _ true (n + 1)).2
      · rw [hbit ha]
    change gapCount (gapBit (ζ.1.2 x)) (trialBit M i e ζ.1.1 x) n + t'
      < departures (ofSteps ζ.1.2) x (l.count x)
    rw [departures_stable hl]
    exact lt_of_lt_of_le (by omega) (hle.trans (hmono hN))

end ArwLongrange.StageB.BoxLegal
