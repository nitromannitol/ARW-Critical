import StoredChips.Main
import StoredChipsGroups.Claims

/-!
The two theorems on groups of `q` chips from the claims. There is one hypothesis for every claim, in
the form "the claims that it uses imply it"; nothing else is assumed. The density theorem is the one
of the folder `stored-chips`. `CyclicRuleRows` and the last steps for the two theorems are proved
here.
-/

open scoped ENNReal

namespace StoredChips.Groups

/-- `CyclicRuleRows` holds by the definition of `cyc`. -/
theorem cyclicRuleRows : CyclicRuleRows := fun _ _ => ⟨rfl, fun _ => rfl⟩

/-- The law of part 2 of Theorem 1, from the product law, its stationarity and uniqueness. -/
lemma law_of (h3 : ProductStationary) (h3b : HeightsAndRemainders) (h4 : AtMostOneStationary)
    (q a : ℕ) (ha : 2 ≤ a) (d : ℕ) [NeZero d] (hq : 1 ≤ q) : Law q a ha d := by
  intro V p p0 hp hp0
  by_cases hV : V.Nonempty
  · set E := Equiv.ofBijective _ (h3b q a ha d hq V) with hE
    set p' : Stable q a V → ℝ := fun x => p0 (E.symm x).1 / (q : ℝ) ^ V.card with hp'
    have hprod : IsProduct ha p0 p' := by
      intro η ξ
      have h1 : E.symm (join ha η ξ) = (η, ξ) := E.symm_apply_apply (η, ξ)
      simp only [hp', h1]
    have h2 : p = p' := h4 q a ha d hq V hV p p' hp (h3 q a ha d hq V hV p0 p' hp0 hprod)
    rw [h2]
    exact hprod
  · exfalso
    have hc : V.card = 0 := Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 hV)
    have h0 : ∀ x, p x = 0 := by
      intro x
      rw [← hp.2.2]
      unfold driven
      rw [hc, Nat.cast_zero, div_zero]
    have h1 := hp.2.1
    simp only [h0, Finset.sum_const_zero] at h1
    exact zero_ne_one h1

/-- Theorem 1 from the density theorem and the claims on the product law. -/
theorem densityStep : DensityStep := by
  intro hD h3 h3b h4 h5 h6 a ha d _
  obtain ⟨-, ρ, hρ1, hρ2, hconc⟩ := hD (cyc a ha) d
  refine ⟨ρ, ?_, ?_, hconc, (hD (cyc a ha) d).1, fun q hq => ?_⟩
  · have hK : (cyc a ha).K 0 1 = 1 := by
      change (PMF.pure ((0 : Fin (a - 1 + 1)) + 1) : PMF _) 1 = 1
      rw [zero_add, PMF.pure_apply_self]
    rw [hK, ENNReal.toReal_one] at hρ1
    norm_num at hρ1 ⊢
    exact hρ1
  · have h1 : ((cyc a ha).B : ℝ) = (a : ℝ) - 1 := by
      change ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1
      rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
    exact h1 ▸ hρ2
  have hlaw := law_of h3 h3b h4 q a ha d hq
  have hcyc : ∀ V : Finset (Site d), V.Nonempty →
      ∃ p0 : Heights (cyc a ha) V → ℝ, StoredChips.IsStationary p0 :=
    fun V hV => ((hD (cyc a ha) d).1 V hV).exists
  refine ⟨?_, hlaw, ?_, ?_⟩
  · intro V hV
    obtain ⟨p0, hp0⟩ := hcyc V hV
    set E := Equiv.ofBijective _ (h3b q a ha d hq V) with hE
    set p' : Stable q a V → ℝ := fun x => p0 (E.symm x).1 / (q : ℝ) ^ V.card with hp'
    have hprod : IsProduct ha p0 p' := by
      intro η ξ
      have h1 : E.symm (join ha η ξ) = (η, ξ) := E.symm_apply_apply (η, ξ)
      simp only [hp', h1]
    have hst := h3 q a ha d hq V hV p0 p' hp0 hprod
    exact ⟨p', hst, fun p hp => h4 q a ha d hq V hV p p' hp hst⟩
  · intro V p p0 hp hp0 I
    exact h6 q a ha d hq V p0 p hp0.2.1 (hlaw V p p0 hp hp0) I
  · intro δ hδ
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    obtain ⟨M, hM⟩ := h5.1 a ha d ρ hconc (δ / q) (div_pos hδ hq0)
    refine ⟨max M 1, fun z m hm p hp => ?_⟩
    have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
    have hV : (cube z m).Nonempty :=
      Fintype.piFinset_nonempty.2 fun i => Finset.nonempty_Ico.2 (by omega)
    obtain ⟨p0, hp0⟩ := hcyc _ hV
    rw [h5.2 q a ha d hq _ hV p0 p hp0.2.1 (hlaw _ p p0 hp hp0)]
    have h1 := hM z m (le_trans (le_max_left _ _) hm) p0 hp0
    rw [show (q : ℝ) * mean p0 StoredChips.average + ((q : ℝ) - 1) / 2
        - ((q : ℝ) * ρ + ((q : ℝ) - 1) / 2) = (q : ℝ) * (mean p0 StoredChips.average - ρ) by ring,
      abs_mul, abs_of_pos hq0]
    exact (mul_le_mul_of_nonneg_left h1 hq0.le).trans_eq (mul_div_cancel₀ δ hq0.ne')

/-- Part 1 of Theorem 2 from the variance formula. -/
theorem transfer_of (hD : StoredChips.DensityTheorem) (h3 : ProductStationary)
    (h3b : HeightsAndRemainders) (h4 : AtMostOneStationary) (h6 : VarianceOfProduct)
    (hcard : ∀ (n m : ℕ) (s : ℤ), 1 ≤ s → s + (m : ℤ) ≤ (n : ℤ) + 1 → (interval n s m).card = m) :
    Transfer := by
  intro a ha β C hc q hq n m s hm hs hsm p hp
  have hn : 1 ≤ n := by omega
  have hV : (line n).Nonempty :=
    Fintype.piFinset_nonempty.2 fun i => Finset.nonempty_Ico.2 (by omega)
  obtain ⟨p0, hp0⟩ := ((hD (cyc a ha) 1).1 (line n) hV).exists
  have hvar := h6 q a ha 1 hq (line n) p0 p hp0.2.1
    (law_of h3 h3b h4 q a ha 1 hq (line n) p p0 hp hp0) (interval n s m)
  rw [hcard n m s hs hsm] at hvar
  have h0 : 0 ≤ var p0 (chips (interval n s m)) :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hp0.1 y) (sq_nonneg _)
  have h1 := hc n m s hm hs hsm p0 hp0
  have h2 : var p (chips (interval n s m)) - ((q : ℝ) ^ 2 - 1) * (m : ℝ) / 12
      = (q : ℝ) ^ 2 * var p0 (chips (interval n s m)) := by
    rw [hvar]
    ring
  rw [h2, mul_assoc]
  exact ⟨mul_nonneg (sq_nonneg _) h0, mul_le_mul_of_nonneg_left h1 (sq_nonneg _)⟩

/-- Theorem 1 from the claims. -/
theorem theorem1_of
    (hRunFromLists : RunFromLists)
    (hLeastAction : LeastAction)
    (hQuotientsFollow : LeastAction → QuotientsFollow)
    (hEndLawsFromLists : EndLawsFromLists)
    (hOneChipAdded : EndLaws → OneChipAdded)
    (hHeightsAndRemainders : HeightsAndRemainders)
    (hProductInvariant : OneChipAdded → HeightsAndRemainders → ProductInvariant)
    (hProductStationaryStep : ProductStationaryStep)
    (hAtMostOneStationary : EndLaws → OneChipAdded → AtMostOneStationary)
    (hMeanOfProduct : HeightsAndRemainders → MeanOfProduct)
    (hVarianceOfProduct : HeightsAndRemainders → VarianceOfProduct) : Theorem1 := by
  have h2 : EndLaws := hEndLawsFromLists hRunFromLists (hQuotientsFollow hLeastAction)
  have h3a : OneChipAdded := hOneChipAdded h2
  exact densityStep HeightStacks.densityTheorem
    (hProductStationaryStep hHeightsAndRemainders (hProductInvariant h3a hHeightsAndRemainders))
    hHeightsAndRemainders (hAtMostOneStationary h2 h3a) (hMeanOfProduct hHeightsAndRemainders)
    (hVarianceOfProduct hHeightsAndRemainders)

/-- Theorem 2 from the claims. `MeanOfProduct` is not used. -/
theorem theorem2_of
    (hRunFromLists : RunFromLists)
    (hLeastAction : LeastAction)
    (hQuotientsFollow : LeastAction → QuotientsFollow)
    (hEndLawsFromLists : EndLawsFromLists)
    (hOneChipAdded : EndLaws → OneChipAdded)
    (hHeightsAndRemainders : HeightsAndRemainders)
    (hProductInvariant : OneChipAdded → HeightsAndRemainders → ProductInvariant)
    (hProductStationaryStep : ProductStationaryStep)
    (hAtMostOneStationary : EndLaws → OneChipAdded → AtMostOneStationary)
    (hVarianceOfProduct : HeightsAndRemainders → VarianceOfProduct)
    (hPairLineBound : EndLaws → OneChipAdded → PairLineBound) : Theorem2 := by
  have h2 : EndLaws := hEndLawsFromLists hRunFromLists (hQuotientsFollow hLeastAction)
  have h3a : OneChipAdded := hOneChipAdded h2
  have h8 : PairLineBound := hPairLineBound h2 h3a
  have ht : Transfer := transfer_of HeightStacks.densityTheorem
    (hProductStationaryStep hHeightsAndRemainders (hProductInvariant h3a hHeightsAndRemainders))
    hHeightsAndRemainders (hAtMostOneStationary h2 h3a) (hVarianceOfProduct hHeightsAndRemainders)
    h8.1
  obtain ⟨β, C, hβ, hβ', hC, hb⟩ := h8.2
  exact ⟨ht, β, C, hβ, hβ', hC, fun q hq => ht 2 le_rfl β C hb q hq⟩

end StoredChips.Groups
