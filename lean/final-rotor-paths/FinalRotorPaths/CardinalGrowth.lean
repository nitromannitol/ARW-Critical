/-
`rowS0` (one more particle) and `rowF1` (strings of first departures), for Proposition `prop:fired`.

`rowS0`: the moves made for `n` particles remain legal for `n + 1`; after them the new particle is at the source, and it
follows the successive arrows until the first vacant site. `rowF1`: at the first departure from a site the walk goes
east, so a newly fired site has its eastern neighbour fired, or that neighbour is the vacant site where the walk ends.
`rowF1` takes `rowC1` (the rows of the old aggregate are intervals) as a hypothesis.
-/
import FinalRotorPaths.RowsCardinal
import AlignedRotor.Process

set_option autoImplicit false

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit

/-! ### S0 -/

private theorem growth_odometer_stackPath (ρ : Stacks (zd 2)) (s : StackState Z2) (z x : Z2) (t : ℕ) :
    odometer (stackPath ρ s z t) x = ((Finset.range t).filter (fun j => (stackWalk ρ s z j).2 = x)).card := by
  induction t with
  | zero => simp [odometer]
  | succ t ih =>
    rw [odometer_stackPath_succ, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : (stackWalk ρ s z t).2 = x
    · rw [if_pos h.symm, if_pos h, Finset.card_insert_of_notMem (by simp)]
    · rw [if_neg (Ne.symm h), if_neg h, add_zero]

/-- **S0.** -/
theorem rowS0_holds : rowS0 := by
  intro n A u A' u' h h'
  obtain ⟨l, hl, hc, hA, hu⟩ := h
  set s0 : StackState Z2 := StackState.init (Pi.single 0 (n : ℤ)) with hs0
  set t0 : StackState Z2 := StackState.init (Pi.single 0 ((n + 1 : ℕ) : ℤ)) with ht0
  set η : Z2 → ℤ := (moveList alignedStack s0 l).σ with hη
  set s : StackState Z2 := moveList alignedStack t0 l with hs
  have hinit : t0 = ⟨s0.σ + Pi.single 0 1, s0.used⟩ := by
    refine StackState.ext ?_ rfl
    show (Pi.single 0 ((n + 1 : ℕ) : ℤ) : Z2 → ℤ) = Pi.single 0 (n : ℤ) + Pi.single 0 1
    rw [Nat.cast_add, Nat.cast_one, Pi.single_add]
  have hsσ : s.σ = η + Pi.single 0 1 := by
    rw [hs, hinit, moveList_add_σ]
  have hsused : ∀ x, s.used x = u x := by
    intro x
    rw [hs, moveList_used, hu]
    exact Nat.zero_add _
  have hs0nonneg : ∀ x, 0 ≤ s0.σ x := by
    intro x
    show (0 : ℤ) ≤ (Pi.single 0 (n : ℤ) : Z2 → ℤ) x
    rw [Pi.single_apply]
    split_ifs <;> omega
  have hη0 : ∀ x, 0 ≤ η x := moveList_σ_nonneg alignedStack hs0nonneg hl
  have hη1 : ∀ x, η x ≤ 1 := hc
  have hmemA : ∀ x, x ∈ A ↔ η x = 1 := fun x => by rw [hA]; rfl
  have hfin : A.Finite := by
    have h1 : (Function.support s0.σ).Finite :=
      (Set.finite_singleton (0 : Z2)).subset Pi.support_single_subset
    refine (support_moveList_finite alignedStack h1 l).subset fun x hx => ?_
    have h2 : η x = 1 := (hmemA x).1 hx
    show η x ≠ 0
    omega
  set p : ℕ → Z2 := fun t => (stackWalk alignedStack s 0 t).2 with hp
  have hex : ∃ t, p t ∉ A := by
    obtain ⟨t, ht⟩ := exists_stackWalk_notMem (ρ := alignedStack) (b := 1 - 1 / (2 * ((2 : ℕ) : ℝ)))
      (fun x y hxy m => IsRotorStack.abs_stackDisc_le alignedStack_isRotorStack_holds hxy m) s 0 hfin.toFinset
    exact ⟨t, by simpa [hp] using ht⟩
  classical
  set k : ℕ := Nat.find hex with hk
  have hpk : p k ∉ A := Nat.find_spec hex
  have hpi : ∀ i < k, p i ∈ A := fun i hi => not_not.1 (Nat.find_min hex hi)
  have hpath : IsLegalSeq alignedStack s (stackPath alignedStack s 0 k) :=
    isLegalSeq_stackPath alignedStack hsσ fun i hi => (hmemA _).1 (hpi i hi)
  have hend : moveList alignedStack t0 (l ++ stackPath alignedStack s 0 k) = (stackWalk alignedStack s 0 k).1 := by
    rw [moveList_append, stackWalk_fst]
  have hendσ : (stackWalk alignedStack s 0 k).1.σ = η + Pi.single (p k) 1 := stackWalk_σ alignedStack hsσ k
  have hpk0 : η (p k) = 0 := by
    have h1 : η (p k) ≠ 1 := fun h1 => hpk ((hmemA _).2 h1)
    have h2 := hη0 (p k)
    have h3 := hη1 (p k)
    omega
  have hagg : IsStackAggregate alignedStack (Pi.single 0 ((n + 1 : ℕ) : ℤ))
      {x | (moveList alignedStack t0 (l ++ stackPath alignedStack s 0 k)).σ x = 1}
      (odometer (l ++ stackPath alignedStack s 0 k)) := by
    refine ⟨l ++ stackPath alignedStack s 0 k, ?_, ?_, rfl, rfl⟩
    · rw [isLegalSeq_append]
      refine ⟨?_, hpath⟩
      rw [← ht0, hinit]
      exact hl.add_σ fun x => by
        rw [Pi.single_apply]
        split_ifs <;> omega
    · intro x
      rw [← ht0, hend, hendσ, Pi.add_apply, Pi.single_apply]
      by_cases hx : x = p k
      · rw [if_pos hx, hx, hpk0, zero_add]
      · rw [if_neg hx, add_zero]
        exact hη1 x
  obtain ⟨hA', hu'⟩ := IsStackAggregate.unique h' hagg
  refine ⟨k, p, rfl, hpi, hpk, ?_, ?_, ?_⟩
  · rw [hA']
    ext x
    rw [Set.mem_setOf_eq, hend, hendσ, Set.mem_insert_iff, Pi.add_apply, Pi.single_apply]
    by_cases hx : x = p k
    · rw [if_pos hx, hx, hpk0]
      simp
    · rw [if_neg hx, add_zero, hmemA]
      simp [hx]
  · intro i _
    have h1 := stackWalk_snd_succ alignedStack s 0 i
    rw [growth_odometer_stackPath, hsused, head_alignedStack] at h1
    exact h1
  · intro x
    have h1 : odometer (l ++ stackPath alignedStack s 0 k) x
        = odometer l x + odometer (stackPath alignedStack s 0 k) x := List.count_append
    rw [hu', h1, growth_odometer_stackPath, hu]

/-! ### F1 -/

private theorem growth_fired_mem {n : ℕ} {A : Set Z2} {u : Z2 → ℕ}
    (h : IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u) {x : Z2} (hx : 0 < u x) : x ∈ A := by
  obtain ⟨l, hl, hc, hA, rfl⟩ := h
  rw [hA]
  exact le_antisymm (hc x)
    (LaplacianGrowth.RotorAggregate.one_le_moveList_σ_of_mem alignedStack x _ l hl (Or.inl (List.count_pos_iff.1 hx)))

/-- **F1.** The strings of first departures, from the intervals of the old rows. -/
theorem rowF1_of (hC1 : rowC1) : rowF1 := by
  intro n A u A' u' h h' hg hiv'
  obtain ⟨k, p, -, hpA, hpk, hA', hdep, hu'⟩ := rowS0_holds n A u A' u' h h'
  have hivA : RowsIv A := (hC1 n A u h).1
  have hmono : ∀ x, u x ≤ u' x := fun x => by rw [hu']; exact Nat.le_add_right _ _
  have hpos : ∀ x, 0 < u' x → u x = 0 → ∃ i < k, p i = x := by
    intro x hx h0
    rw [hu', h0, Nat.zero_add, Finset.card_pos] at hx
    obtain ⟨i, hi⟩ := hx
    rw [Finset.mem_filter, Finset.mem_range] at hi
    exact ⟨i, hi⟩
  have hwalk : ∀ i < k, 0 < u' (p i) := by
    intro i hi
    rw [hu']
    refine Nat.add_pos_right _ (Finset.card_pos.2 ⟨i, ?_⟩)
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hi, rfl⟩
  have hfired : ∀ x, 0 < u' x → x ∈ A := by
    intro x hx
    rcases Nat.eq_zero_or_pos (u x) with h0 | h0
    · obtain ⟨i, hi, rfl⟩ := hpos x hx h0
      exact hpA i hi
    · exact growth_fired_mem h h0
  -- a newly fired site with no fired eastern neighbour has the last site of the walk there
  have hnew : ∀ x, 0 < u' x → u x = 0 → u' (x + step 0) = 0 → x + step 0 = p k := by
    intro x hx h0 h1
    classical
    have hex : ∃ i, i < k ∧ p i = x := hpos x hx h0
    obtain ⟨hik, hix⟩ := Nat.find_spec hex
    set i := Nat.find hex with hi
    have hfirst : (Finset.range i).filter (fun j => p j = p i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j hj hji
      rw [Finset.mem_range] at hj
      exact Nat.find_min hex hj ⟨lt_trans hj hik, hji.trans hix⟩
    have hstep := hdep i hik
    rw [hfirst, Finset.card_empty, hix, h0, show departureDir (0 + 0) = 0 from rfl] at hstep
    rcases Nat.lt_or_ge (i + 1) k with hlt | hge
    · have h2 := hwalk (i + 1) hlt
      rw [hstep, h1] at h2
      exact absurd h2 (lt_irrefl 0)
    · rw [← hstep, show i + 1 = k by omega]
  have hrow : RowsIv {x | 0 < u' x} := by
    intro x hx m hm j
    induction j with
    | zero =>
      intro _
      rw [zero_nsmul, add_zero]
      exact hx
    | succ j ih =>
      intro hj
      have hy : 0 < u' (x + j • step 0) := ih (by omega)
      have hsucc : x + (j + 1) • step 0 = x + j • step 0 + step 0 := by rw [succ_nsmul, add_assoc]
      show 0 < u' (x + (j + 1) • step 0)
      rcases Nat.eq_zero_or_pos (u' (x + (j + 1) • step 0)) with h1 | h1
      swap
      · exact h1
      exfalso
      have hjm : j + 1 ≠ m := by
        intro he
        rw [he] at h1
        have : 0 < u' (x + m • step 0) := hm
        omega
      rw [hsucc] at h1
      have hz : x + j • step 0 + (m - j) • step 0 = x + m • step 0 := by
        rw [add_assoc, ← add_nsmul, show j + (m - j) = m by omega]
      have hbetween : ∀ i ≤ m - j, x + j • step 0 + i • step 0 ∈ A :=
        hivA _ (hfired _ hy) (m - j) (by rw [hz]; exact hfired _ hm)
      rcases Nat.eq_zero_or_pos (u (x + j • step 0)) with h0 | h0
      · have h2 := hbetween 1 (by omega)
        rw [one_nsmul, hnew _ hy h0 h1] at h2
        exact hpk h2
      · have h2 := hbetween 2 (by omega)
        rw [two_nsmul, ← add_assoc] at h2
        exact hg.2 _ h0 (Nat.eq_zero_of_le_zero (h1 ▸ hmono _)) h2
  by_cases hbad : ∃ x, 0 < u x ∧ u' (x + step 0) = 0 ∧ p k = x + step 0 + step 0
  · obtain ⟨x, h0, h1, h2⟩ := hbad
    have hx : 0 < u' x := lt_of_lt_of_le h0 (hmono x)
    have htwo : x + (2 : ℕ) • step 0 = p k := by rw [two_nsmul, ← add_assoc, h2]
    have hmid : x + (1 : ℕ) • step 0 ∈ A' :=
      hiv' x (by rw [hA']; exact Set.mem_insert_of_mem _ (hfired x hx)) 2
        (by rw [htwo, hA']; exact Set.mem_insert _ _) 1 (by omega)
    rw [one_nsmul, hA', Set.mem_insert_iff] at hmid
    refine Or.inr ⟨x, hx, h1, hmid.resolve_left fun he => ?_, by rw [hA', h2]⟩
    rw [h2] at he
    exact step_ne_zero 0 (by simpa using he.symm)
  · refine Or.inl ⟨hrow, fun x hx h1 hmem => ?_⟩
    rw [hA', Set.mem_insert_iff] at hmem
    rcases Nat.eq_zero_or_pos (u x) with h0 | h0
    · have hend := hnew x hx h0 h1
      rcases hmem with he | he
      · rw [← hend] at he
        exact step_ne_zero 0 (by simpa using he)
      · have h2 : x + (1 : ℕ) • step 0 ∈ A :=
          hivA x (hfired x hx) 2 (by rw [two_nsmul, ← add_assoc]; exact he) 1 (by omega)
        rw [one_nsmul, hend] at h2
        exact hpk h2
    · rcases hmem with he | he
      · exact hbad ⟨x, h0, h1, he.symm⟩
      · exact hg.2 x h0 (Nat.eq_zero_of_le_zero (h1 ▸ hmono _)) he

end FinalRotors
