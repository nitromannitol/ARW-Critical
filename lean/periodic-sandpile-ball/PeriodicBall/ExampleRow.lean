import PeriodicBall.Root

/-!
# Row 27: the example of the detector graphs is regular

The neighbours of a label are its `i` shifts modulo `3 d` in the other copy. They are distinct,
because `i < 3 d`.
-/

set_option autoImplicit false

namespace LaplacianGrowth.PeriodicBall

private theorem mod_of_lt_two_mul {n x : ℕ} (h : x < 2 * n) :
    x % n = if x < n then x else x - n := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Row 27. -/
theorem row27_holds : Row27 := by
  intro d hd i a
  have hk : idx i < 3 * d := by
    have := i.1.isLt
    unfold idx
    split <;> omega
  obtain ⟨c, a⟩ := a
  have ha := a.isLt
  cases c with
  | false =>
    have h : (exampleGraph d i).neighborSet (false, a) =
        (fun s : ℕ => ((true, ⟨(a.val + s) % (3 * d), Nat.mod_lt _ (by omega)⟩) : Label d)) ''
          (Finset.range (idx i) : Set ℕ) := by
      ext ⟨c', b⟩
      simp only [SimpleGraph.mem_neighborSet, exampleGraph, SimpleGraph.fromRel_adj, Set.mem_image,
        Finset.coe_range, Set.mem_Iio]
      constructor
      · rintro ⟨-, ⟨-, hc, s, hs, hb⟩ | ⟨-, hc, -⟩⟩
        · exact ⟨s, hs, Prod.ext hc.symm (Fin.ext hb.symm)⟩
        · cases hc
      · rintro ⟨s, hs, h⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨by simp, Or.inl ⟨trivial, rfl, s, hs, rfl⟩⟩
    rw [h, Set.InjOn.ncard_image, Set.ncard_coe_finset, Finset.card_range]
    intro s hs t ht hst
    have hs' : s < idx i := by simpa using hs
    have ht' : t < idx i := by simpa using ht
    have hv : (a.val + s) % (3 * d) = (a.val + t) % (3 * d) :=
      congrArg Fin.val (Prod.mk.inj hst).2
    rw [mod_of_lt_two_mul (by omega), mod_of_lt_two_mul (by omega)] at hv
    split_ifs at hv <;> omega
  | true =>
    have h : (exampleGraph d i).neighborSet (true, a) =
        (fun s : ℕ =>
          ((false, ⟨(a.val + (3 * d - s)) % (3 * d), Nat.mod_lt _ (by omega)⟩) : Label d)) ''
          (Finset.range (idx i) : Set ℕ) := by
      ext ⟨c', b⟩
      have hb' := b.isLt
      simp only [SimpleGraph.mem_neighborSet, exampleGraph, SimpleGraph.fromRel_adj, Set.mem_image,
        Finset.coe_range, Set.mem_Iio]
      constructor
      · rintro ⟨-, ⟨hc, -⟩ | ⟨hc, -, s, hs, hb⟩⟩
        · cases hc
        · refine ⟨s, hs, Prod.ext hc.symm (Fin.ext ?_)⟩
          change (a.val + (3 * d - s)) % (3 * d) = b.val
          rw [mod_of_lt_two_mul (by omega)] at hb
          rcases Nat.eq_zero_or_pos s with rfl | hs0
          · rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
            split_ifs at hb <;> omega
          · rw [mod_of_lt_two_mul (by omega)]
            split_ifs at hb ⊢ <;> omega
      · rintro ⟨s, hs, h⟩
        have hc : false = c' := congrArg (fun p : Label d => p.1) h
        have hv : (a.val + (3 * d - s)) % (3 * d) = b.val :=
          congrArg (fun p : Label d => p.2.val) h
        subst hc
        refine ⟨by simp, Or.inr ⟨rfl, trivial, s, hs, ?_⟩⟩
        rw [mod_of_lt_two_mul (by omega)]
        rcases Nat.eq_zero_or_pos s with rfl | hs0
        · rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt ha] at hv
          split_ifs <;> omega
        · rw [mod_of_lt_two_mul (by omega)] at hv
          split_ifs at hv ⊢ <;> omega
    rw [h, Set.InjOn.ncard_image, Set.ncard_coe_finset, Finset.card_range]
    intro s hs t ht hst
    have hs' : s < idx i := by simpa using hs
    have ht' : t < idx i := by simpa using ht
    have hv : (a.val + (3 * d - s)) % (3 * d) = (a.val + (3 * d - t)) % (3 * d) :=
      congrArg Fin.val (Prod.mk.inj hst).2
    have e : ∀ r, r < idx i → (a.val + (3 * d - r)) % (3 * d) =
        if r ≤ a.val then a.val - r else a.val + (3 * d - r) := fun r hr => by
      split
      · rw [show a.val + (3 * d - r) = a.val - r + 3 * d by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [e s hs', e t ht'] at hv
    split_ifs at hv <;> omega

end LaplacianGrowth.PeriodicBall
