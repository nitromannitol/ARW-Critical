import ArwDensity.Conservation

/-
An infinite odometer passes to the neighbours. Take a legal list with many jumps from `x` to the
neighbour `y`, and then use `y` as long as it is active, at most `M` times. If `y` stops being
active, at most one particle is left there, so by the count of particles it was used `M` times.
-/

open ArwMonotonicity

namespace ArwDensity

theorem propagateStep_holds : PropagateStep := by
  intro hC d ω x p hJ hx
  set y := nbr x p with hy
  have hxy : x ≠ y := (nbr_ne x p).symm
  rw [ENat.eq_top_iff_forall_ge]
  intro M
  obtain ⟨k, hk⟩ := hJ (M + 1)
  have hbig : (k : ℕ∞) < odometer d ω x := by
    rw [hx]; exact ENat.natCast_lt_top k
  unfold odometer odoV at hbig
  simp only [lt_iSup_iff] at hbig
  obtain ⟨V, l, hl, hkl⟩ := hbig
  have hkl : k < l.count x := by exact_mod_cast hkl
  set P : ℕ → Prop := fun n => Legal d (insert y V) ω (l ++ List.replicate n y) with hP
  have hP0 : P 0 := by
    simp only [hP, List.replicate_zero, List.append_nil]
    exact hl.mono (Finset.subset_insert _ _)
  classical
  set n := Nat.findGreatest P M with hn
  have hPn : P n := Nat.findGreatest_spec (zero_le : 0 ≤ M) hP0
  have hcount : M ≤ (l ++ List.replicate n y).count y := by
    rcases (Nat.findGreatest_le M : n ≤ M).eq_or_lt with h | h
    · rw [List.count_append, List.count_replicate_self]
      omega
    · have hnot : ¬ P (n + 1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self n) h
      have hstop : actives ((runList d ω (l ++ List.replicate n y)).1 y) = 0 := by
        by_contra h0
        apply hnot
        simp only [hP, List.replicate_succ', ← List.append_assoc]
        rw [legal_snoc]
        exact ⟨hPn, Finset.mem_insert_self _ _, Nat.pos_of_ne_zero h0⟩
      have hle : count ((runList d ω (l ++ List.replicate n y)).1 y) ≤ 1 := by
        cases hs : (runList d ω (l ++ List.replicate n y)).1 y with
        | none => simp [count]
        | some j =>
          rw [hs] at hstop
          simp only [actives, Option.getD_some] at hstop
          simp [count, hstop]
      have hc := hC d (insert y V) ω _ hPn x y hxy
      have hx' : (l ++ List.replicate n y).count x = l.count x := by
        rw [List.count_append, List.count_replicate]
        simp [hxy.symm]
      rw [hx'] at hc
      have hj := jumpsTo_mono ω x y hkl.le
      omega
  unfold odometer odoV
  refine le_iSup_of_le (insert y V) (le_iSup₂_of_le (l ++ List.replicate n y) hPn ?_)
  exact_mod_cast hcount

end ArwDensity
