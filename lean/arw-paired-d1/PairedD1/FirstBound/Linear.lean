/-
The gluing identity, `scale:eq:linear`, as algebra. The fractions of the two halves cancel
in the sum, and the weighted sum telescopes.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps

namespace ArwHyper

theorem P1_Linear_holds : P1_Linear := by
  intro K s hs0 hmono R L
  simp only
  set N : ℝ := (s K : ℝ) with hN
  have hN1 : (N + 1) ≠ 0 := by
    have : (0 : ℝ) ≤ N := by rw [hN]; positivity
    linarith
  set u : ℕ → ℝ := fun i => R i - L i - (R i - L (i + 1)) / (((s (i + 1) - s i : ℕ) : ℝ) + 1)
    with hu
  set v : ℕ → ℝ := fun i =>
    L (i + 1) - R (i + 1) - (L (i + 1) - R i) / (((s (i + 1) - s i : ℕ) : ℝ) + 1) with hv
  have huv : ∀ i, u i + v i = R i - L i + L (i + 1) - R (i + 1) := by
    intro i
    simp only [hu, hv]
    ring
  set F : ℕ → ℝ := fun i => (N * R i - (N + 1) * L i + (s i : ℝ) * (L i - R i) + R i * 0) / (N + 1)
    with hF
  have hterm : ∀ i < K,
      (1 - (s i : ℝ) / (N + 1)) * u i + (1 - ((s (i + 1) : ℝ) + 1) / (N + 1)) * v i
        = F i - F (i + 1) := by
    intro i hi
    have hm : ((s (i + 1) - s i : ℕ) : ℝ) = (s (i + 1) : ℝ) - s i := Nat.cast_sub (hmono i hi)
    have hm1 : (s (i + 1) : ℝ) - s i + 1 ≠ 0 := by
      have : (0 : ℝ) ≤ ((s (i + 1) - s i : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [hm] at this
      linarith
    have hvm : ((s (i + 1) : ℝ) - s i + 1) * v i
        = ((s (i + 1) : ℝ) - s i) * L (i + 1) - ((s (i + 1) : ℝ) - s i + 1) * R (i + 1) + R i := by
      simp only [hv, hm]
      rw [mul_sub, mul_div_cancel₀ _ hm1]
      ring
    have h1 : (1 - (s i : ℝ) / (N + 1)) * u i + (1 - ((s (i + 1) : ℝ) + 1) / (N + 1)) * v i
        = (1 - (s i : ℝ) / (N + 1)) * (u i + v i)
          - (((s (i + 1) : ℝ) - s i + 1) * v i) / (N + 1) := by ring
    rw [h1, huv, hvm]
    simp only [hF]
    field_simp
    ring
  have hfirst : R 0 - L 0 - (R 0 - L K) / (N + 1)
      = ∑ i ∈ Finset.range K,
        ((1 - (s i : ℝ) / (N + 1)) * u i + (1 - ((s (i + 1) : ℝ) + 1) / (N + 1)) * v i) := by
    rw [Finset.sum_congr rfl fun i hi => hterm i (Finset.mem_range.1 hi), Finset.sum_range_sub']
    simp only [hF, hs0, ← hN, Nat.cast_zero]
    field_simp
    ring
  have hcast : ∀ i, (((s (i + 1) + 1 : ℕ)) : ℝ) = (s (i + 1) : ℝ) + 1 := fun i => by push_cast; ring
  refine ⟨?_, ?_⟩
  · simp only [Nat.cast_add, Nat.cast_one]
    exact hfirst
  · have hsum : ∑ i ∈ Finset.range K, (u i + v i) = R 0 - L 0 + L K - R K := by
      have h1 : ∀ i ∈ Finset.range K, u i + v i = (R i - L i) - (R (i + 1) - L (i + 1)) :=
        fun i _ => by rw [huv]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_range_sub' fun i => R i - L i]
      ring
    have h2 : ∑ i ∈ Finset.range K,
        ((1 - (1 - (s i : ℝ) / (N + 1))) * u i
          + (1 - (1 - ((s (i + 1) : ℝ) + 1) / (N + 1))) * v i)
        = ∑ i ∈ Finset.range K, (u i + v i) - ∑ i ∈ Finset.range K,
          ((1 - (s i : ℝ) / (N + 1)) * u i + (1 - ((s (i + 1) : ℝ) + 1) / (N + 1)) * v i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [Nat.cast_add, Nat.cast_one]
    rw [h2, hsum, ← hfirst]
    ring

end ArwHyper

#print axioms ArwHyper.P1_Linear_holds
