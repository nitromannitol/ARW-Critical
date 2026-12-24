/-
`WJEnoughPiece`: if the walk stays in `S` and makes `n` jumps, the chosen order makes `n` jumps.
If the chosen order stops, it is stabilizing and least action applies. If it never stops, some
site of `S` is toppled more often than any given number of times.
-/
import Threshold.WJReach

open MeasureTheory ArwMonotonicity ArwDensity

namespace ArwThreshold

variable {d : ℕ}

private lemma jumpsOut_mono' (ω : Env d) (x : Site d) : Monotone (jumpsOut d (stk ω) x) :=
  fun _ _ h => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

/-- More topplings at every site give more jumps. -/
lemma jumpCount_mono (ω : Env d) (l m : List (Site d)) (h : ∀ x, l.count x ≤ m.count x) :
    jumpCount ω l ≤ jumpCount ω m := by
  have hs : l.toFinset ⊆ m.toFinset := fun x hx => by
    rw [List.mem_toFinset] at hx ⊢
    exact List.count_pos_iff.1 ((List.count_pos_iff.2 hx).trans_le (h x))
  rw [jumpCount_eq_sum ω l _ hs]
  exact Finset.sum_le_sum fun x _ => jumpsOut_mono' ω x (h x)

private lemma long_legal (ω : Env d) (n : ℕ) (h : (n : ℕ∞) ≤ J ω) (hn : 0 < n) :
    ∃ l, Legal ω l ∧ n ≤ jumpCount ω l := by
  have h1 : ((n - 1 : ℕ) : ℕ∞) < J ω := (Nat.cast_lt.2 (Nat.sub_lt hn one_pos)).trans_le h
  unfold J at h1
  obtain ⟨l, h2⟩ := lt_iSup_iff.1 h1
  obtain ⟨hl, h3⟩ := lt_iSup_iff.1 h2
  refine ⟨l, hl, ?_⟩
  have := Nat.cast_lt.1 h3
  omega

private lemma many_jumps (ω : Env d) (hω : Good ω) (x : Site d) (p : Fin d × Bool) (n : ℕ) :
    ∃ N, n ≤ jumpsOut d (stk ω) x N := by
  obtain ⟨t, ht, hc⟩ := (hω x p).exists_subset_card_eq n
  refine ⟨t.sup id + 1, hc ▸ Finset.card_le_card fun j hj => Finset.mem_filter.2
    ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)), ?_⟩⟩
  have e : ω.2 x j = some p := ht hj
  change ω.2 x j ≠ none
  rw [e]
  exact Option.some_ne_none p

theorem wjEnough_holds : WJEnoughPiece := by
  intro hLA hL d ω hω S hV n hn
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · exact ⟨0, by omega⟩
  obtain ⟨l, hl, hln⟩ := long_legal ω n hn h0
  by_cases hstop : ∃ T, (chosen S T (initState ω.1) ω.2).length < T
  · obtain ⟨T, hT⟩ := hstop
    obtain ⟨hm, -, -, hst⟩ := hL d ω S T
    have hstable : StableFor (fun _ => 1) ω (chosen S T (initState ω.1) ω.2) := by
      intro x
      have h0 : actives ((runList ω (chosen S T (initState ω.1) ω.2)).1 x) = 0 := by
        by_cases hx : x ∈ S
        · exact hst hT x hx
        · by_contra c
          exact hx (hV ⟨_, hm, Nat.pos_of_ne_zero c⟩)
      simp [h0]
    exact ⟨T, hln.trans (jumpCount_mono ω _ _ (hLA d (fun _ => 1) ω (fun _ => le_rfl) l _
      (legal_iff_legalFor.1 hl) (legal_iff_legalFor.1 hm) hstable).1)⟩
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    swap
    · exact hd
    have : jumpCount ω l = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j _ h => h ?_)
      cases hj : (stk ω).2 x j with
      | none => rfl
      | some p => exact p.1.elim0
    omega
  choose N hN using fun x : Site d => many_jumps ω hω x (⟨0, hd⟩, true) n
  set M := S.sup N with hM
  have hlen : S.card * M + 1 ≤ (chosen S (S.card * M + 1) (initState ω.1) ω.2).length :=
    not_lt.1 fun c => hstop ⟨_, c⟩
  obtain ⟨-, -, hmem, -⟩ := hL d ω S (S.card * M + 1)
  set m := chosen S (S.card * M + 1) (initState ω.1) ω.2 with hm
  have hx : ∃ x ∈ S, M < m.count x := by
    by_contra c
    have c' : ∀ x ∈ S, m.count x ≤ M := fun x hx => not_lt.1 fun h => c ⟨x, hx, h⟩
    have h1 : ∑ x ∈ S, m.count x = m.length := by
      have := Multiset.sum_count_eq_card (s := S) (m := (m : Multiset (Site d)))
        (fun a ha => hmem a ha)
      simpa using this
    have h2 := Finset.sum_le_card_nsmul S (fun x => m.count x) M c'
    rw [smul_eq_mul] at h2
    omega
  obtain ⟨x, hxS, hx⟩ := hx
  refine ⟨S.card * M + 1, (hN x).trans ((jumpsOut_mono' ω x
    ((Finset.le_sup hxS).trans (hM ▸ hx.le))).trans ?_)⟩
  have hmx : x ∈ m.toFinset :=
    List.mem_toFinset.2 (List.count_pos_iff.1 (lt_of_le_of_lt (Nat.zero_le _) hx))
  exact Finset.single_le_sum (f := fun y => jumpsOut d (stk ω) y (m.count y))
    (fun _ _ => Nat.zero_le _) hmx

end ArwThreshold
