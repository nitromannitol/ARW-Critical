/-
Symmetry in final rotors, the rotor and its potential. The four slacks at `x` add up to one,
so exactly one arc has slack one; it starts at `T_a(x)`. Then `halfStep - W` does not depend on the direction, which
gives the potential `V`.
-/
import FinalRotors.F

namespace FinalRotors

open AlignedRotor AlignedRotor.Circuit Complex

namespace F4b

private lemma val_shift : ∀ t d : Fin 4,
    (((d - 1 - t : Fin 4).val : ℤ)) = ((d - t : Fin 4).val : ℤ) - 1 + 4 * (if t = d then 1 else 0) := by decide

private lemma pdir_shift (t d : Fin 4) : pdir (d - 1) t - pdir d t = 1 / 4 - (if t = d then 1 else 0) := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (val_shift t d)
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ite, Int.cast_natCast, Int.cast_one,
    Int.cast_zero, Int.cast_ofNat] at h
  unfold pdir
  rw [h]; ring

end F4b

open F4b in
/-- The rotor and its potential. -/
theorem rotorsOfHeight_holds : rotorsOfHeight := by
  intro hbas q m hq T k ℓ _ W hW
  have hqC : toC q ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hq
    linarith
  have hq0 : q ≠ 0 := by
    intro h0
    apply hqC
    rw [h0]; apply Complex.ext <;> simp [toC]
  obtain ⟨hfin, hcard, -⟩ := hbas q hq0
  have hNpos : (0 : ℝ) < NN q := Complex.normSq_pos.2 hqC
  have four : ∀ f : Fin 4 → ℝ, ∑ d, f (d - 1) = ∑ d, f d := fun f => Equiv.sum_comp (Equiv.subRight (1 : Fin 4)) f
  have sumcost : ∀ x, ∑ d, acost T k ℓ x d = 1 := by
    intro x
    unfold acost
    simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib]
    rw [four (fun d => mB T k ℓ x d)]
    simp
  choose n hn using fun x d => hW.slack x d
  have one : ∀ x, ∃ t : Fin 4, ∀ d, n x d = if t = d then 1 else 0 := by
    intro x
    have h1 : ∑ d, (n x d : ℝ) = 1 := by
      simp only [← hn]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sumcost, four (fun d => W x d)]
      ring
    have h2 : ∑ d, n x d = 1 := by exact_mod_cast h1
    rw [Fin.sum_univ_four] at h2
    have : (n x 0 = 1 ∧ n x 1 = 0 ∧ n x 2 = 0 ∧ n x 3 = 0) ∨ (n x 0 = 0 ∧ n x 1 = 1 ∧ n x 2 = 0 ∧ n x 3 = 0) ∨
        (n x 0 = 0 ∧ n x 1 = 0 ∧ n x 2 = 1 ∧ n x 3 = 0) ∨ (n x 0 = 0 ∧ n x 1 = 0 ∧ n x 2 = 0 ∧ n x 3 = 1) := by
      omega
    rcases this with ⟨a, b, c, e⟩ | ⟨a, b, c, e⟩ | ⟨a, b, c, e⟩ | ⟨a, b, c, e⟩
    · refine ⟨0, fun d => ?_⟩
      fin_cases d
      exacts [a, b, c, e]
    · refine ⟨1, fun d => ?_⟩
      fin_cases d
      exacts [a, b, c, e]
    · refine ⟨2, fun d => ?_⟩
      fin_cases d
      exacts [a, b, c, e]
    · refine ⟨3, fun d => ?_⟩
      fin_cases d
      exacts [a, b, c, e]
  choose t ht using one
  have slack : ∀ x d, acost T k ℓ x d - (W x (d - 1) - W x d) = if t x = d then 1 else 0 := by
    intro x d
    rw [hn, ht]; split_ifs <;> simp
  have tight : ∀ x d, t x ≠ d ↔ acost T k ℓ x d = W x (d - 1) - W x d := by
    intro x d
    rw [← sub_eq_zero (a := acost T k ℓ x d), slack]
    split_ifs with h <;> simp [h]
  have Eper : ∀ x z d, stepVal (T.E0 k) (x + mulG q z) d = stepVal (T.E0 k) x d := by
    intro x z d
    have hFp : ∀ i j, T.E0 k i (x + mulG q z - unitStep j) = T.E0 k i (x - unitStep j) := by
      intro i j; rw [add_sub_right_comm]; exact T.E0_per _ _ _ _
    unfold stepVal
    rw [T.E0_per, T.E0_per, hFp, hFp]
  have costper : ∀ x z d, acost T k ℓ (x + mulG q z) d = acost T k ℓ x d := by
    intro x z d
    unfold acost mB
    rw [Eper, Eper]
  have tper : ∀ x z, t (x + mulG q z) = t x := by
    intro x z
    by_contra hne
    have h1 := (tight (x + mulG q z) (t x)).1 hne
    rw [costper, hW.per, hW.per] at h1
    exact (tight x (t x)).2 h1 rfl
  have shift : ∀ x d, halfStep T (t x) k ℓ x (d - 1) - W x (d - 1) = halfStep T (t x) k ℓ x d - W x d := by
    intro x d
    have h1 := pdir_shift (t x) d
    have h2 := slack x d
    unfold acost mB at h2
    unfold halfStep
    linarith
  have flat : ∀ x d, halfStep T (t x) k ℓ x d - W x d = halfStep T (t x) k ℓ x 0 - W x 0 := by
    intro x d
    have h1 : halfStep T (t x) k ℓ x 0 - W x 0 = halfStep T (t x) k ℓ x 1 - W x 1 := shift x 1
    have h2 : halfStep T (t x) k ℓ x 1 - W x 1 = halfStep T (t x) k ℓ x 2 - W x 2 := shift x 2
    have h3 : halfStep T (t x) k ℓ x 2 - W x 2 = halfStep T (t x) k ℓ x 3 - W x 3 := shift x 3
    fin_cases d
    · rfl
    · exact h1.symm
    · exact (h1.trans h2).symm
    · exact (h1.trans (h2.trans h3)).symm
  set V0 : Z2 → ℝ := fun x => W x 0 - halfStep T (t x) k ℓ x 0 with hV0
  set c : ℝ := (∑ x ∈ hfin.toFinset, V0 x) / NN q with hc
  have pot : ∀ x d, V0 x - c + halfStep T (t x) k ℓ x d = W x d - c := by
    intro x d
    have h1 := flat x d
    simp only [hV0]
    linarith
  refine ⟨t, fun x => V0 x - c, tper, ?_, ?_, ?_, tight⟩
  · intro x z
    have h1 : halfStep T (t (x + mulG q z)) k ℓ (x + mulG q z) 0 = halfStep T (t x) k ℓ x 0 := by
      unfold halfStep
      rw [tper, Eper]
    simp only [hV0]
    rw [h1, hW.per]
  · rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hN : (hfin.toFinset.card : ℝ) = NN q := by rw [← hcard, Set.ncard_eq_toFinset_card _ hfin]
    rw [hN, hc, mul_div_cancel₀ _ hNpos.ne', sub_self]
  · intro x d
    rw [pot, pot, hW.edge x d]

#print axioms rotorsOfHeight_holds

end FinalRotors
