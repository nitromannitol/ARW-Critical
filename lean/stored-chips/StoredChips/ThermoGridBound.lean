import StoredChips.Network
import StoredChips.DeletionSteps
import StoredChips.Claims.DeletionAndGridBound

/-
Taken from `lean/arw-stacks/ArwStacks/ThermoGridBound.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
The large cube, given a bound for every copy: if the density on the large cube deviates, then many
copies deviate. Deleting the sites outside the copies costs the ratio of the determinants, the
copies are then at most independent, and there are at most `2 ^ (m ^ d)` sets of copies.
-/

open MeasureTheory Filter Matrix
open ArwMonotonicity ArwDensity
open scoped ENNReal Topology Classical

open ArwStacks

namespace HeightStacks

namespace Th

/-- Step 3: the probability that the density on the cube of side `n` deviates by more than `δ` is
at most `Q * 2 ^ (m ^ d) * q ^ ⌈δ m ^ d / (4 B)⌉`, `B` the bound of the heights, where `Q` bounds the ratio of the determinants for
the `m ^ d` copies and `q` bounds the probability that one copy deviates by more than `δ / 2`. -/
theorem GridBound_of
    (hDS : ∀ (Ht : Type) [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
      [MeasurableSingletonClass Ht] (β : Measure (Seq Ht)), SiteStationary β →
      Delete β ∧ Separated β)
    (hGF : ArwStacks.Th.GridFactsAll) (hBad : ∀ (Ht : Type) [Alphabet Ht], BadCubes Ht) :
    GridBound := by
  intro Ht _ _ _ _ β hβ hB d _ ρ hρ δ hδ0 hδ1 R n hR hN Q hQ q hq hcopy
  obtain ⟨hDel, hSep⟩ := hDS Ht β hβ
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  obtain ⟨hsub, hsep, -⟩ := hGF d hd R n hR
  have hAC : copies d R (n / (R + 1)) ⊆ cube d n := by
    unfold copies
    exact Finset.biUnion_subset.2 hsub
  -- The event that the copy with index `k` deviates by more than `δ / 2`.
  let F : ∀ k : Site d, Set (copy d R k → Ht) := fun k =>
    {η | δ / 2 < |dev d (copy d R k) ρ η|}
  -- The event that all copies with index in `I` deviate, read on the union of the copies.
  let G : Finset (Site d) → Set (copies d R (n / (R + 1)) → Ht) := fun I =>
    {η | ∀ k ∈ I, ∀ h : copy d R k ⊆ copies d R (n / (R + 1)), res d h η ∈ F k}
  -- The sets of indices which are large enough.
  let S := (cube d (n / (R + 1))).powerset.filter
    (fun I => δ / (4 * topHgt Ht) * ((n / (R + 1) : ℕ) : ℝ) ^ d ≤ I.card)
  -- A deviation on the large cube forces the deviation of all copies of some large set.
  have hcover : {η : cube d n → Ht | δ < |dev d (cube d n) ρ η|}
      ⊆ ⋃ I ∈ S, {η : cube d n → Ht | res d hAC η ∈ G I} := by
    intro η hη
    obtain ⟨I, hIK, hcard, hI⟩ := hBad Ht hB d R n hR ρ hρ δ hδ0 hδ1 hsub hsep hN η hη
    refine Set.mem_iUnion₂.2 ⟨I, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hIK, hcard⟩, ?_⟩
    intro k hk h
    exact hI k hk (h.trans hAC)
  -- For one large set of indices: delete the sites outside the copies, then use independence.
  have hone : ∀ I ∈ S, law d β (cube d n) {η | res d hAC η ∈ G I}
      ≤ Q * q ^ ⌈δ / (4 * topHgt Ht) * ((n / (R + 1) : ℕ) : ℝ) ^ d⌉₊ := by
    intro I hIS
    obtain ⟨hIK, hcard⟩ := Finset.mem_filter.1 hIS
    have hIK := Finset.mem_powerset.1 hIK
    refine (hDel d (cube d n) _ hAC (G I)).trans (mul_le_mul' hQ ?_)
    calc law d β (copies d R (n / (R + 1))) (G I)
          ≤ ∏ k ∈ I, law d β (copy d R k) (F k) := hSep d _ (copy d R) hsep F I hIK
      _ ≤ ∏ _k ∈ I, q := Finset.prod_le_prod fun k hk => hcopy k (hIK hk)
      _ = q ^ I.card := Finset.prod_const q
      _ ≤ _ := pow_le_pow_of_le_one zero_le hq (Nat.ceil_le.2 hcard)
  -- There are at most `2 ^ (m ^ d)` sets of indices.
  have hcardS : S.card ≤ 2 ^ ((n / (R + 1)) ^ d) := by
    calc S.card ≤ (cube d (n / (R + 1))).powerset.card := Finset.card_filter_le _ _
      _ = 2 ^ ((n / (R + 1)) ^ d) := by
        rw [Finset.card_powerset]
        congr 1
        generalize n / (R + 1) = m
        simp [ArwDensity.cube, Fintype.card_piFinset, Int.card_Ico]
  calc law d β (cube d n) {η | δ < |dev d (cube d n) ρ η|}
      ≤ law d β (cube d n) (⋃ I ∈ S, {η : cube d n → Ht | res d hAC η ∈ G I}) :=
        measure_mono hcover
    _ ≤ ∑ I ∈ S, law d β (cube d n) {η | res d hAC η ∈ G I} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _I ∈ S, Q * q ^ ⌈δ / (4 * topHgt Ht) * ((n / (R + 1) : ℕ) : ℝ) ^ d⌉₊ := Finset.sum_le_sum hone
    _ = S.card * (Q * q ^ ⌈δ / (4 * topHgt Ht) * ((n / (R + 1) : ℕ) : ℝ) ^ d⌉₊) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ ((n / (R + 1)) ^ d) * (Q * q ^ ⌈δ / (4 * topHgt Ht) * ((n / (R + 1) : ℕ) : ℝ) ^ d⌉₊) := by
        gcongr
        exact_mod_cast hcardS
    _ = _ := by ring

end Th

end HeightStacks
