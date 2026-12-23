/-
The radius of the point source: the final heights are at most `3`, the toppled sites lie
strictly inside the square of radius `rad`, and `u(1, 0) = 1`.
-/
module

public import DimRed.Later.PointBasic
public import LatticeProb.Sandpile.FdBR.Stabilize

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

/-- The library stabilization theorem for `pv`: a time `T` from which on the odometer is
`pv`, a stable configuration, and a box outside of which `pv` vanishes. -/
theorem radFacts_stab (n : ℕ) :
    (∃ T : ℕ, ∀ t : ℕ, T ≤ t → Sandpile.podo (source 2 n) t = pv n) ∧
      (∀ x : Site 2, sig 2 n x < 4) ∧
      ∃ K : ℕ, ∀ x : Site 2, ∀ i, (K : ℤ) ≤ |x i| → pv n x = 0 := by
  have hs : ∀ x : Site 2, source 2 n x
      = (2 * ((2 : ℕ) : ℤ) - 2) + (n : ℤ) * Sandpile.dirac 0 x := fun _ => rfl
  obtain ⟨T, hT, hst, K, hK⟩ :=
    Sandpile.fdbr_podo_stabilizes (d := 2) (by norm_num) n (source 2 n) hs
  set T' := Classical.epsilon fun T : ℕ => ∀ t : ℕ, T ≤ t →
    Sandpile.podo (source 2 n) t = Sandpile.podo (source 2 n) T with hT'def
  have hT' : ∀ t : ℕ, T' ≤ t → Sandpile.podo (source 2 n) t = Sandpile.podo (source 2 n) T' :=
    Classical.epsilon_spec (p := fun T : ℕ => ∀ t : ℕ, T ≤ t →
      Sandpile.podo (source 2 n) t = Sandpile.podo (source 2 n) T) ⟨T, hT⟩
  have hpv : pv n = Sandpile.podo (source 2 n) T' := rfl
  have heq : Sandpile.podo (source 2 n) T' = Sandpile.podo (source 2 n) T := by
    rw [← hT' (max T T') (le_max_right _ _), hT (max T T') (le_max_left _ _)]
  refine ⟨⟨T', fun t ht => by rw [hpv, hT' t ht]⟩, fun x => ?_, K, fun x i hi => ?_⟩
  · rw [point_sig, hpv, heq]
    have := hst x
    norm_num at this ⊢
    exact this
  · rw [hpv, heq]
    refine hK x ?_
    unfold Sandpile.supNormNat
    have h1 : (x i).natAbs ≤ Finset.univ.sup fun i => (x i).natAbs :=
      Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)
    rw [Int.abs_eq_natAbs] at hi
    omega

theorem radFacts_holds : SourceMonotone → RadFacts := by
  intro hS n
  obtain ⟨_, hst, K, hK⟩ := radFacts_stab n
  have h3 : ∀ x : Site 2, sig 2 n x ≤ 3 := fun x => by
    have := hst x
    omega
  -- the set whose infimum is `rad`
  set R : Set ℕ := {r : ℕ | ∀ x : Site 2, sig 2 n x ≠ 2 * ((2 : ℕ) : ℤ) - 2 →
    ∀ i, |x i| ≤ (r : ℤ)} with hRdef
  have hrad : rad 2 n = sInf R := rfl
  have hR : ∀ r : ℕ, r ∈ R ↔ ∀ x : Site 2, sig 2 n x ≠ 2 → ∀ i, |x i| ≤ (r : ℤ) := by
    intro r
    simp only [hRdef, Set.mem_ofPred_eq]
    norm_num
  have hne : R.Nonempty := by
    refine ⟨K + 1, (hR _).2 fun x hx i => ?_⟩
    by_contra h
    apply hx
    have hi : (K : ℤ) + 2 ≤ |x i| := by push_cast at h; omega
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0] at hi
      simp at hi
      omega
    have hfar : ∀ y : Site 2, |x i| - 1 ≤ |y i| → pv n y = 0 := fun y hy =>
      hK y i (by omega)
    have hunit : ∀ j : Fin 2, |x i| - 1 ≤ |(x + unit j) i| ∨ (x + unit j) i = x i - 1 := by
      intro j
      simp only [Pi.add_apply, unit, Pi.single_apply]
      split
      · rcases abs_cases (x i) with h | h <;> rcases abs_cases (x i + 1) with h' | h' <;> omega
      · rw [add_zero]; omega
    have hnb : ∀ j : Fin 2, pv n (x + unit j) = 0 ∧ pv n (x - unit j) = 0 := by
      intro j
      constructor
      · refine hfar _ ?_
        simp only [Pi.add_apply, unit, Pi.single_apply]
        split
        · rcases abs_cases (x i) with h | h <;> rcases abs_cases (x i + 1) with h' | h' <;> omega
        · rw [add_zero]; omega
      · refine hfar _ ?_
        simp only [Pi.sub_apply, unit, Pi.single_apply]
        split
        · rcases abs_cases (x i) with h | h <;> rcases abs_cases (x i - 1) with h' | h' <;> omega
        · rw [sub_zero]; omega
    rw [point_sig, point_source_of_ne n hx0]
    simp only [Sandpile.lap, Sandpile.nbrSumZ, (hnb _).1, (hnb _).2, hfar x (by omega),
      add_zero, Finset.sum_const_zero, mul_zero, sub_zero]
  have hmem : rad 2 n ∈ R := hrad ▸ Nat.sInf_mem hne
  have hsupp : ∀ x : Site 2, 0 < pv n x → ∀ i, |x i| < (rad 2 n : ℤ) := by
    intro x hx i
    by_contra hi
    rw [not_lt] at hi
    -- the farthest toppled site on the axis
    have haxis : 0 < pv n ![(rad 2 n : ℤ), 0] := by
      refine lt_of_lt_of_le hx (hS n _ _ _ (Equiv.swap 0 i) fun j => ?_)
      fin_cases j
      · simpa using hi
      · simp
    set P : ℕ → Prop := fun m => 0 < pv n ![(m : ℤ), 0] with hP
    have hbound : ∀ m : ℕ, P m → m ≤ K := by
      intro m hm
      by_contra h
      have : pv n ![(m : ℤ), 0] = 0 := hK _ 0 (by simp; omega)
      simp only [hP] at hm
      omega
    classical
    set M := Nat.findGreatest P K with hM
    have hPM : P M := Nat.findGreatest_spec (hbound _ haxis) haxis
    have hRM : rad 2 n ≤ M := Nat.le_findGreatest (hbound _ haxis) haxis
    have hnext : pv n ![(M : ℤ) + 1, 0] = 0 := by
      have h0 := point_pv_nonneg n ![(M : ℤ) + 1, 0]
      by_contra h
      have h1 : P (M + 1) := by
        simp only [hP]
        push_cast
        omega
      have h2 : M + 1 ≤ M := Nat.le_findGreatest (hbound _ h1) h1
      omega
    have hsig : sig 2 n ![(M : ℤ) + 1, 0] ≠ 2 := by
      have hx0 : (![(M : ℤ) + 1, 0] : Site 2) ≠ 0 := by
        intro h
        have := congrFun h 0
        simp at this
        omega
      rw [point_sig, point_source_of_ne n hx0, point_lap, hnext,
        show (M : ℤ) + 1 - 1 = M by ring]
      have h1 := point_pv_nonneg n ![(M : ℤ) + 1 + 1, 0]
      have h2 := point_pv_nonneg n ![(M : ℤ) + 1, 0 + 1]
      have h3 := point_pv_nonneg n ![(M : ℤ) + 1, 0 - 1]
      have h4 : 0 < pv n ![(M : ℤ), 0] := hPM
      omega
    have := (hR _).1 hmem _ hsig 0
    simp only [Matrix.cons_val_zero] at this
    rw [abs_of_nonneg (by positivity)] at this
    omega
  refine ⟨h3, hsupp, fun h1 => ?_⟩
  -- some site at sup distance exactly `rad` has a final height other than `2`
  have hnot : rad 2 n - 1 ∉ R := by
    intro h
    have : sInf R ≤ rad 2 n - 1 := Nat.sInf_le h
    omega
  rw [hR] at hnot
  push Not at hnot
  obtain ⟨x, hx, i, hxi⟩ := hnot
  have hxR := (hR _).1 hmem x hx
  have hi : |x i| = (rad 2 n : ℤ) := by
    have := hxR i
    omega
  have hx0 : x ≠ 0 := by
    intro h
    rw [h] at hi
    simp at hi
    omega
  have hpx : pv n x = 0 := by
    have h0 := point_pv_nonneg n x
    by_contra h
    have := hsupp x (by omega) i
    omega
  have hnb : ∃ j : Fin 2, 0 < pv n (x + unit j) ∨ 0 < pv n (x - unit j) := by
    by_contra h
    push Not at h
    apply hx
    have hz : ∀ j : Fin 2, pv n (x + unit j) = 0 ∧ pv n (x - unit j) = 0 := fun j =>
      ⟨le_antisymm (h j).1 (point_pv_nonneg _ _), le_antisymm (h j).2 (point_pv_nonneg _ _)⟩
    rw [point_sig, point_source_of_ne n hx0]
    simp only [Sandpile.lap, Sandpile.nbrSumZ, (hz _).1, (hz _).2, hpx,
      add_zero, Finset.sum_const_zero, mul_zero, sub_zero]
  have hpos : 0 < pv n ![(rad 2 n : ℤ) - 1, 0] := by
    have key : ∀ y : Site 2, 0 < pv n y → (rad 2 n : ℤ) - 1 ≤ |y i| →
        0 < pv n ![(rad 2 n : ℤ) - 1, 0] := by
      intro y hy hyi
      refine lt_of_lt_of_le hy (hS n _ _ _ (Equiv.swap 0 i) fun j => ?_)
      fin_cases j
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, Equiv.swap_apply_left]
        rw [abs_of_nonneg (by omega)]
        exact hyi
      · simp
    have habs : ∀ z : ℤ, |z| ≤ 1 → (rad 2 n : ℤ) - 1 ≤ |x i + z| := by
      intro z hz
      have := abs_sub_abs_le_abs_sub (x i) (-z)
      rw [abs_neg, sub_neg_eq_add] at this
      omega
    obtain ⟨j, h | h⟩ := hnb
    · refine key _ h ?_
      simp only [Pi.add_apply, unit, Pi.single_apply]
      split
      · exact habs 1 (by simp)
      · exact habs 0 (by simp)
    · refine key _ h ?_
      simp only [Pi.sub_apply, unit, Pi.single_apply, sub_eq_add_neg]
      split
      · exact habs (-1) (by simp)
      · rw [neg_zero]; exact habs 0 (by simp)
  have hle : pv n ![(rad 2 n : ℤ) - 1, 0] ≤ 1 := by
    have hz : pv n ![(rad 2 n : ℤ), 0] = 0 := by
      have h0 := point_pv_nonneg n ![(rad 2 n : ℤ), 0]
      by_contra h
      have := hsupp ![(rad 2 n : ℤ), 0] (by omega) 0
      simp at this
    have hx0' : (![(rad 2 n : ℤ), 0] : Site 2) ≠ 0 := by
      intro h
      have := congrFun h 0
      simp at this
      omega
    have h := h3 ![(rad 2 n : ℤ), 0]
    rw [point_sig, point_source_of_ne n hx0', point_lap, hz] at h
    have h1 := point_pv_nonneg n ![(rad 2 n : ℤ) + 1, 0]
    have h2 := point_pv_nonneg n ![(rad 2 n : ℤ), 0 + 1]
    have h4 := point_pv_nonneg n ![(rad 2 n : ℤ), 0 - 1]
    omega
  unfold pu
  omega

end DimRed.Later
