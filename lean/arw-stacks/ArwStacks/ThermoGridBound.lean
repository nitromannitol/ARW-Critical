/-
The large cube, given a bound for every copy: if the density on the large cube deviates, then many
copies deviate. Deleting the sites outside the copies costs the ratio of the determinants, the
copies are then at most independent, and there are at most `2 ^ (m ^ d)` sets of copies.
-/
import ArwStacks.ThermoCut

open MeasureTheory Filter Matrix
open ArwMonotonicity ArwDensity
open scoped ENNReal Topology Classical

namespace ArwStacks

namespace Th

/-- Step 3: the probability that the density on the cube of side `n` deviates by more than `δ` is
at most `Q * 2 ^ (m ^ d) * q ^ ⌈δ m ^ d / 4⌉`, where `Q` bounds the ratio of the determinants for
the `m ^ d` copies and `q` bounds the probability that one copy deviates by more than `δ / 2`. -/
theorem GridBound_of : Delete → Separated → GridFactsAll → BadCubes → GridBound := by
  intro hDel hSep hGF hBad d _ hd β ρ hρ δ hδ0 hδ1 R n hR hN Q hQ q hq hcopy
  obtain ⟨hsub, hsep, -⟩ := hGF d hd R n hR
  have hAC : copies d R (n / (R + 1)) ⊆ cube d n := by
    unfold copies
    exact Finset.biUnion_subset.2 hsub
  -- The event that the copy with index `k` deviates by more than `δ / 2`.
  let F : ∀ k : Site d, Set (copy d R k → Bool) := fun k =>
    {η | δ / 2 < |dev d (copy d R k) ρ η|}
  -- The event that all copies with index in `I` deviate, read on the union of the copies.
  let G : Finset (Site d) → Set (copies d R (n / (R + 1)) → Bool) := fun I =>
    {η | ∀ k ∈ I, ∀ h : copy d R k ⊆ copies d R (n / (R + 1)), res d h η ∈ F k}
  -- The sets of indices which are large enough.
  let S := (cube d (n / (R + 1))).powerset.filter
    (fun I => δ / 4 * ((n / (R + 1) : ℕ) : ℝ) ^ d ≤ I.card)
  -- A deviation on the large cube forces the deviation of all copies of some large set.
  have hcover : {η : cube d n → Bool | δ < |dev d (cube d n) ρ η|}
      ⊆ ⋃ I ∈ S, {η : cube d n → Bool | res d hAC η ∈ G I} := by
    intro η hη
    obtain ⟨I, hIK, hcard, hI⟩ := hBad d R n hR ρ hρ δ hδ0 hδ1 hsub hsep hN η hη
    refine Set.mem_iUnion₂.2 ⟨I, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hIK, hcard⟩, ?_⟩
    intro k hk h
    exact hI k hk (h.trans hAC)
  -- For one large set of indices: delete the sites outside the copies, then use independence.
  have hone : ∀ I ∈ S, law d β (cube d n) {η | res d hAC η ∈ G I}
      ≤ Q * q ^ ⌈δ / 4 * ((n / (R + 1) : ℕ) : ℝ) ^ d⌉₊ := by
    intro I hIS
    obtain ⟨hIK, hcard⟩ := Finset.mem_filter.1 hIS
    have hIK := Finset.mem_powerset.1 hIK
    refine (hDel d β (cube d n) _ hAC (G I)).trans (mul_le_mul' hQ ?_)
    calc law d β (copies d R (n / (R + 1))) (G I)
          ≤ ∏ k ∈ I, law d β (copy d R k) (F k) := hSep d β _ (copy d R) hsep F I hIK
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
      ≤ law d β (cube d n) (⋃ I ∈ S, {η : cube d n → Bool | res d hAC η ∈ G I}) :=
        measure_mono hcover
    _ ≤ ∑ I ∈ S, law d β (cube d n) {η | res d hAC η ∈ G I} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _I ∈ S, Q * q ^ ⌈δ / 4 * ((n / (R + 1) : ℕ) : ℝ) ^ d⌉₊ := Finset.sum_le_sum hone
    _ = S.card * (Q * q ^ ⌈δ / 4 * ((n / (R + 1) : ℕ) : ℝ) ^ d⌉₊) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ ((n / (R + 1)) ^ d) * (Q * q ^ ⌈δ / 4 * ((n / (R + 1) : ℕ) : ℝ) ^ d⌉₊) := by
        gcongr
        exact_mod_cast hcardS
    _ = _ := by ring

end Th

end ArwStacks
