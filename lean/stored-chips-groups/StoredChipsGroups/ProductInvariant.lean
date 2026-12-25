import StoredChips.Main
import StoredChipsGroups.Claims

/-!
The product of the stationary law of the cyclic rule with uniform remainders is unchanged by the
addition of one chip at every single site (`ProductInvariant`). For each vector of remainders the
law of the quotients is kept, and the map that raises one remainder by one modulo `q` is a
bijection.
-/

namespace StoredChips.Groups

variable {d : ℕ}

/-- The stationary law of a rule is unchanged by an addition at every single site. -/
private lemma site_invariant [NeZero d] (R : Rule) (V : Finset (Site d)) (hV : V.Nonempty)
    (p0 : Heights R V → ℝ) (hp0 : StoredChips.IsStationary p0) (i : V) (y : Heights R V) :
    ∑ x, p0 x * StoredChips.ends (x, Pi.single i 1) y = p0 y := by
  have h3a : HeightStacks.P3a1 := HeightStacks.P3a1_holds
  have h4m : HeightStacks.T4a := HeightStacks.T4a_holds
  have h4a : HeightStacks.P4a := HeightStacks.P4a_holds
  have h4b : HeightStacks.P4b := HeightStacks.P4b_holds h3a HeightStacks.P3a2_holds h4m h4a
  have h5a : HeightStacks.P5a := HeightStacks.P5a_holds HeightStacks.T1b_holds h3a
  obtain ⟨hinv, hst⟩ := HeightStacks.P5b_holds h4m h4a h4b h5a h3a R d V hV
  have he : p0 = HeightStacks.statVec R V :=
    ((HeightStacks.densityTheorem R d).1 V hV).unique hp0 hst
  rw [he]
  exact hinv i y

/-- Raising the remainder at `i` by one modulo `q` is injective. -/
private lemma rotate_injective {q : ℕ} (hq : 1 ≤ q) {V : Finset (Site d)} (i : V) :
    Function.Injective fun ξ : V → Fin q =>
      Function.update ξ i ⟨((ξ i : ℕ) + 1) % q, Nat.mod_lt _ hq⟩ := by
  intro ξ ζ h
  funext j
  have hj := congrFun h j
  by_cases hji : j = i
  · rw [hji] at hj ⊢
    simp only [Function.update_self] at hj
    have h1 : ((ξ i : ℕ) + 1) % q = ((ζ i : ℕ) + 1) % q := congrArg Fin.val hj
    have h2 : (ξ i : ℕ) % q = (ζ i : ℕ) % q := Nat.ModEq.add_right_cancel' 1 h1
    rw [Nat.mod_eq_of_lt (ξ i).isLt, Nat.mod_eq_of_lt (ζ i).isLt] at h2
    exact Fin.ext h2
  · simpa only [Function.update_of_ne hji] using hj

/-- **ProductInvariant** from the end law of one addition and the pairs of heights and
remainders. -/
theorem productInvariant : OneChipAdded → HeightsAndRemainders → ProductInvariant := by
  intro h3a h3b q a ha d _ hq V hV p0 p hp0 hprod i y
  have hprod' : ∀ (η : Heights (cyc a ha) V) (ξ : V → Fin q),
      p (join ha η ξ) = p0 η / (q : ℝ) ^ V.card := hprod
  obtain ⟨⟨η', ξ'⟩, rfl⟩ := (h3b q a ha d hq V).surjective y
  change ∑ x, p x * ends q a (val x + Pi.single i 1) (val (join ha η' ξ')) = p (join ha η' ξ')
  -- for a fixed vector of remainders the law of the quotients is kept
  have hinner : ∀ ξ : V → Fin q, ∑ η : Heights (cyc a ha) V, p (join ha η ξ)
      * ends q a (val (join ha η ξ) + Pi.single i 1) (val (join ha η' ξ'))
      = if ξ' = Function.update ξ i ⟨((ξ i : ℕ) + 1) % q, Nat.mod_lt _ hq⟩ then
          p0 η' / (q : ℝ) ^ V.card else 0 := by
    intro ξ
    simp only [hprod', h3a q a ha d hq V i]
    by_cases h1 : ξ' = Function.update ξ i ⟨((ξ i : ℕ) + 1) % q, Nat.mod_lt _ hq⟩
    · simp only [ite_eq_left h1]
      by_cases h2 : (ξ i : ℕ) + 1 = q
      · simp only [ite_eq_left h2]
        rw [← site_invariant (cyc a ha) V hV p0 hp0 i η', Finset.sum_div]
        exact Finset.sum_congr rfl fun η _ => by ring
      · simp only [ite_eq_right h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]
    · simp only [ite_eq_right h1, mul_zero, Finset.sum_const_zero]
  have hre : ∑ x, p x * ends q a (val x + Pi.single i 1) (val (join ha η' ξ'))
      = ∑ z : Heights (cyc a ha) V × (V → Fin q), p (join ha z.1 z.2)
        * ends q a (val (join ha z.1 z.2) + Pi.single i 1) (val (join ha η' ξ')) :=
    ((h3b q a ha d hq V).sum_comp fun x =>
      p x * ends q a (val x + Pi.single i 1) (val (join ha η' ξ'))).symm
  rw [hre, Fintype.sum_prod_type_right]
  simp only [hinner]
  -- exactly one vector of remainders is raised to `ξ'`
  obtain ⟨ξ₀, hξ₀⟩ := (Finite.injective_iff_surjective.1 (rotate_injective hq i)) ξ'
  have h0 : ξ' = Function.update ξ₀ i ⟨((ξ₀ i : ℕ) + 1) % q, Nat.mod_lt _ hq⟩ := hξ₀.symm
  rw [Finset.sum_eq_single ξ₀]
  · rw [ite_eq_left h0, hprod']
  · intro ξ _ hne
    exact ite_eq_right fun h => hne (rotate_injective hq i (h.symm.trans h0))
  · intro h
    exact absurd (Finset.mem_univ _) h

end StoredChips.Groups
